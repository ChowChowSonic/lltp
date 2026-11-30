//! The sample `Language` implementation: a C backend that prints every node the
//! emitter surface can dispatch to.
//!
//! Two rules make this the reference backend rather than a quick printer.
//!
//! 1. **Terminators have one owner.** An `emit_*` method prints its node only. The
//!    statement line (`line`) is the only place that writes a newline, and the only place
//!    that writes a `;` for a statement that needs one. `do { … } while (g);` is the one
//!    node whose `;` belongs to its shape rather than to the statement, so `emit_loop` writes
//!    it there.
//! 2. **Every arm answers.** A node C can express prints as C; a node C cannot express
//!    reports `Err` and keeps its `allows_*()` flag false. `unreachable!()` is reserved
//!    for the case the trait documents - a capability claimed without an override - so a
//!    gap in this file is never mistaken for a policy violation.
//!
//! `fmt::Result` carries no message, so `Err(fmt::Error)` cannot name the node that
//! failed; `pipeline()` reports it as `PipelineError::ModuleEmissionError`, and the arms
//! that report it name themselves in a comment.

use std::cell::Cell;
use std::fmt::{self, Write};

use crate::backend::{ExprEmitter, Language, LowerTarget, StmtEmitter};
use crate::hir::expr::{
    BinaryExpr, CallExpr, CastExpr, CmpExpr, FieldExpr, IndexExpr, UnaryExpr, VarExpr,
};
use crate::hir::op::{BinOp, CastKind, Cmp, FloatCmp, IntCmp, UnOp};
use crate::hir::stmt::{
    GotoStmt, IfStmt, InvokeStmt, LabelStmt, LetStmt, LoopStmt, RetStmt, SwitchStmt, TryCatchStmt,
};
use crate::hir::ty::StructTy;
use crate::hir::{Expr, FnSig, Function, Lit, Module, Stmt, Ty, stmt::LoopKind};

/// C operator precedences, tightest first, so `needs_parens` can compare them.
///
/// There is no entry for a relational or equality comparison: `wrapped` reports those
/// nodes as already grouped, so `needs_parens` never asks for their precedence.
const POSTFIX: u8 = 1;
const UNARY: u8 = 2;
const CAST: u8 = 3;
const MULTIPLICATIVE: u8 = 4;
const ADDITIVE: u8 = 5;
const SHIFT: u8 = 6;
const BIT_AND: u8 = 9;
const BIT_XOR: u8 = 10;
const BIT_OR: u8 = 11;
const LOGICAL_AND: u8 = 12;
const LOGICAL_OR: u8 = 13;

/// A C backend that covers the whole emitter surface.
///
/// The depth is carried on the backend because `StmtEmitter` has no place for it, which
/// means one instance prints one at a time. Function-level parallelism (2.1.4) therefore
/// needs one backend per thread rather than a shared one.
#[derive(Debug, Clone, Default)]
pub struct CLanguage {
    /// The depth the statement layer prints at.
    depth: Cell<usize>,
}

impl CLanguage {
    pub fn new() -> Self {
        CLanguage::default()
    }

    fn indent(&self, out: &mut impl Write) -> fmt::Result {
        for _ in 0..self.depth.get() {
            write!(out, "\t")?;
        }
        Ok(())
    }

    fn enter(&self) {
        self.depth.set(self.depth.get() + 1);
    }

    fn leave(&self) {
        self.depth.set(self.depth.get() - 1);
    }

    /// One statement per line. This is the only place a newline is written, and the only
    /// place a `;` is written for a statement that needs one.
    fn line(&self, stmt: &Stmt, out: &mut impl Write) -> fmt::Result {
        self.indent(out)?;
        self.emit_stmt(stmt, out)?;
        if takes_semicolon(stmt) {
            write!(out, ";")?;
        }
        writeln!(out)?;
        Ok(())
    }

    fn lines(&self, stmts: &[Stmt], out: &mut impl Write) -> fmt::Result {
        for stmt in stmts {
            self.line(stmt, out)?;
        }
        Ok(())
    }

    /// Write `child` as an operand of a node whose own precedence is `parent`.
    fn operand(&self, child: &Expr, parent: u8, right: bool, out: &mut impl Write) -> fmt::Result {
        if needs_parens(parent, child, right) {
            write!(out, "(")?;
            self.emit_expr(child, out)?;
            write!(out, ")")?;
        } else {
            self.emit_expr(child, out)?;
        }
        Ok(())
    }

    /// `And`/`Or` on booleans print as the logical operators, which is what the source
    /// meant; on other widths they are the bitwise ones.
    fn binary_symbol(&self, op: &BinOp, bools: bool) -> (&'static str, u8) {
        match op {
            BinOp::Add | BinOp::FAdd => (" + ", ADDITIVE),
            BinOp::Sub | BinOp::FSub => (" - ", ADDITIVE),
            BinOp::Mul | BinOp::FMul => (" * ", MULTIPLICATIVE),
            BinOp::SDiv | BinOp::UDiv | BinOp::FDiv => (" / ", MULTIPLICATIVE),
            BinOp::SRem | BinOp::URem => (" % ", MULTIPLICATIVE),
            BinOp::Shl => (" << ", SHIFT),
            BinOp::LShr | BinOp::AShr => (" >> ", SHIFT),
            BinOp::And => {
                if bools {
                    (" && ", LOGICAL_AND)
                } else {
                    (" & ", BIT_AND)
                }
            }
            BinOp::Or => {
                if bools {
                    (" || ", LOGICAL_OR)
                } else {
                    (" | ", BIT_OR)
                }
            }
            BinOp::Xor => (" ^ ", BIT_XOR),
            // `frem` has no C operator: `emit_binary_op` prints it as `fmod`.
            BinOp::FRem => ("", POSTFIX),
        }
    }

    fn cmp_symbol(&self, pred: &Cmp) -> &'static str {
        match pred {
            Cmp::Int(ip) => match ip {
                IntCmp::Eq => "==",
                IntCmp::Ne => "!=",
                IntCmp::Slt | IntCmp::Ult => "<",
                IntCmp::Sle | IntCmp::Ule => "<=",
                IntCmp::Sgt | IntCmp::Ugt => ">",
                IntCmp::Sge | IntCmp::Uge => ">=",
            },
            Cmp::Float(fp) => match fp {
                FloatCmp::Oeq | FloatCmp::Ueq => "==",
                FloatCmp::One | FloatCmp::Une => "!=",
                FloatCmp::Olt | FloatCmp::Ult => "<",
                FloatCmp::Ole | FloatCmp::Ule => "<=",
                FloatCmp::Ogt | FloatCmp::Ugt => ">",
                FloatCmp::Oge | FloatCmp::Uge => ">=",
                // `ord` and `uno` compare nothing: they say whether a value is a number,
                // so they have no operator and `emit_cmp` prints them as the test itself.
                FloatCmp::Ord | FloatCmp::Uno | FloatCmp::False | FloatCmp::True => "",
            },
        }
    }

    /// Whether the body already carries the step as a statement, which is what recovery
    /// produces: `InductionVar.step` is a fact about the latch, not extra work to print.
    fn carries_step(stmts: &[Stmt], name: &str, step: &Expr) -> bool {
        stmts.iter().any(|s| match s {
            Stmt::Let(bind) => {
                matches!(&*bind.dest, Expr::Var(v) if v.name == name) && *bind.src == *step
            }
            _ => false,
        })
    }

    fn isnan(&self, e: &Expr, out: &mut impl Write) -> fmt::Result {
        write!(out, "isnan(")?;
        self.emit_expr(e, out)?;
        write!(out, ")")?;
        Ok(())
    }

    /// The C spelling of a type as it appears in a cast. An `Array` has no
    /// spelling: its length belongs to the declarator, so it prints through `decl`. An
    /// `Opaque` is a type the pipeline already knows it cannot express.
    fn type_name(t: &Ty) -> Result<String, fmt::Error> {
        Ok(match t {
            Ty::Void => "void".to_string(),
            Ty::Bool | Ty::Int(1, _) => "_Bool".to_string(),
            Ty::Int(bits @ (8 | 16 | 32 | 64), signed) => {
                if *signed {
                    format!("int{bits}_t")
                } else {
                    format!("uint{bits}_t")
                }
            }
            Ty::Float(32) => "float".to_string(),
            Ty::Float(64) => "double".to_string(),
            // A pointee the inference never proved stays unresolvable, and `void *` is the
            // only C reading for it.
            Ty::Ptr(inner) if inner.has_unresolved_pointee() => "void *".to_string(),
            Ty::Ptr(inner) => format!("{} *", Self::type_name(inner)?),
            Ty::Struct(s) => format!("struct {}", s.name),
            // A width C has no exact type for, an array declarator, or a type the
            // pipeline already knows it cannot express.
            Ty::Array(..) | Ty::Opaque(_) | Ty::Int(..) | Ty::Float(..) => return Err(fmt::Error),
        })
    }

    /// A declaration of `name`: the declarator is where an array's length goes.
    fn decl(&self, ty: &Ty, name: &str, out: &mut impl Write) -> fmt::Result {
        match ty {
            Ty::Array(elem, len) => write!(out, "{} {name}[{len}]", Self::type_name(elem)?)?,
            other => write!(out, "{} {name}", Self::type_name(other)?)?,
        }
        Ok(())
    }

    fn proto(&self, sig: &FnSig, named: bool, out: &mut impl Write) -> fmt::Result {
        write!(out, "{} {}(", Self::type_name(&sig.ret)?, sig.name)?;
        if sig.params.is_empty() && !sig.variadic {
            write!(out, "void")?;
        }
        for (i, p) in sig.params.iter().enumerate() {
            if i > 0 {
                write!(out, ", ")?;
            }
            if named {
                self.decl(&p.ty, &p.name, out)?;
            } else {
                write!(out, "{}", Self::type_name(&p.ty)?)?;
            }
        }
        if sig.variadic {
            if !sig.params.is_empty() {
                write!(out, ", ")?;
            }
            write!(out, "...")?;
        }
        write!(out, ")")?;
        Ok(())
    }

    /// Every struct in `ty`, each collected after the structs it contains: C cannot use
    /// a struct before it has been defined.
    fn collect_structs<'a>(t: &'a Ty, seen: &mut Vec<&'a StructTy>) {
        match t {
            Ty::Array(elem, _) => Self::collect_structs(elem, seen),
            Ty::Ptr(inner) => Self::collect_structs(inner, seen),
            Ty::Struct(s) => {
                for (_, field) in &s.fields {
                    Self::collect_structs(field, seen);
                }
                if !seen.iter().any(|n| n.name == s.name) {
                    seen.push(s);
                }
            }
            _ => (),
        }
    }
}

/// Whether the statement's text needs a `;` from the statement line.
fn takes_semicolon(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::Let(_)
            | Stmt::Eval(_)
            | Stmt::Ret(_)
            | Stmt::Break
            | Stmt::Continue
            | Stmt::Goto(_)
            | Stmt::Unreachable
    )
}

/// Whether a node's own printing is already wrapped, so nothing around it can regroup
/// it.
fn wrapped(e: &Expr) -> bool {
    match e {
        Expr::Var(_)
        | Expr::Literal(_)
        | Expr::Call(_)
        | Expr::Index(_)
        | Expr::Field(_)
        | Expr::Cast(_)
        | Expr::Cmp(_)
        | Expr::Nop => true,
        // The unsigned forms print themselves wrapped, because their cast binds tighter
        // than the operator.
        Expr::BinaryOp(b) => {
            matches!(
                b.op,
                BinOp::UDiv | BinOp::URem | BinOp::LShr | BinOp::Shl | BinOp::FRem
            )
        }
        _ => false,
    }
}

fn precedence(e: &Expr) -> u8 {
    match e {
        Expr::UnaryOp(_) => UNARY,
        Expr::Cast(_) => CAST,
        Expr::BinaryOp(b) => match b.op {
            BinOp::Mul | BinOp::SDiv | BinOp::UDiv | BinOp::FDiv | BinOp::FRem => MULTIPLICATIVE,
            BinOp::Add | BinOp::Sub | BinOp::FAdd | BinOp::FSub => ADDITIVE,
            BinOp::Shl | BinOp::LShr | BinOp::AShr => SHIFT,
            BinOp::And => BIT_AND,
            BinOp::Or => BIT_OR,
            BinOp::Xor => BIT_XOR,
            _ => POSTFIX,
        },
        _ => POSTFIX,
    }
}

fn needs_parens(parent: u8, child: &Expr, right: bool) -> bool {
    if wrapped(child) {
        return false;
    }
    let child_prec = precedence(child);
    // Equal precedence on the right of a left-associative operator has to be grouped, and
    // a chain of comparisons is not associative at all.
    child_prec > parent || (child_prec == parent && right)
}

fn is_bool(e: &Expr) -> bool {
    e.ty() == Ty::Bool
}

fn int_bits(t: &Ty) -> Option<usize> {
    match t {
        Ty::Int(bits, _) => Some(*bits),
        Ty::Bool => Some(1),
        _ => None,
    }
}

/// `i1` has no exact-width C type, so a single bit is carried in `uint8_t`.
fn unsigned_type(bits: Option<usize>) -> Result<String, fmt::Error> {
    Ok(match bits {
        Some(1 | 8) => "uint8_t".to_string(),
        Some(16) => "uint16_t".to_string(),
        Some(32) => "uint32_t".to_string(),
        Some(64) => "uint64_t".to_string(),
        _ => return Err(fmt::Error),
    })
}

/// Which signedness a cast proves for a type LLVM reports without one. `Ty::Int` takes
/// its signedness from the uses, and `From<BasicTypeEnum>` can only guess the C reading,
/// so `kind` is the fact that settles it.
fn refine_signedness(kind: &CastKind, dtype: &Ty) -> Ty {
    match (kind, dtype) {
        (CastKind::ZExt, Ty::Int(bits, true)) => Ty::Int(*bits, false),
        (CastKind::SExt, Ty::Int(bits, false)) => Ty::Int(*bits, true),
        (CastKind::FpToUi, Ty::Int(bits, _)) => Ty::Int(*bits, false),
        (CastKind::FpToSi, Ty::Int(bits, _)) => Ty::Int(*bits, true),
        _ => dtype.clone(),
    }
}

impl ExprEmitter for CLanguage {
    fn emit_expr(&self, expr: &Expr, out: &mut impl Write) -> fmt::Result {
        match expr {
            Expr::Literal(l) => self.emit_literal(l, out),
            Expr::Var(v) => self.emit_variable(v, out),
            Expr::UnaryOp(u) => self.emit_unary_op(u, out),
            Expr::BinaryOp(b) => self.emit_binary_op(b, out),
            Expr::Cmp(c) => self.emit_cmp(c, out),
            Expr::Call(c) => self.emit_call(c, out),
            Expr::Index(i) => self.emit_index(i, out),
            Expr::Field(f) => self.emit_field(f, out),
            Expr::Cast(c) => self.emit_cast(c, out),
            Expr::Nop => Ok(()),
        }
    }

    fn emit_variable(&self, expr: &VarExpr, out: &mut impl Write) -> fmt::Result {
        write!(out, "{}", expr.name)?;
        Ok(())
    }

    fn emit_literal(&self, expr: &Lit, out: &mut impl Write) -> fmt::Result {
        match expr {
            // `value` is the sign-extended constant held in a `u64`, so a negative
            // constant has to be read back as `i64` rather than printed as its bit pattern.
            Lit::Int { value, bits: 1, .. } => write!(out, "{}", if *value != 0 { 1 } else { 0 })?,
            Lit::Int {
                value,
                bits,
                signed,
            } => {
                let t = Self::type_name(&Ty::Int(*bits, *signed))?;
                if *signed {
                    let v = *value as i64;
                    if v == i64::MIN {
                        write!(out, "(({t})(-9223372036854775807LL - 1))")?;
                    } else {
                        write!(out, "(({t}){v}LL)")?;
                    }
                } else {
                    write!(out, "(({t}){value}ULL)")?;
                }
            }
            // C17 has no `true`/`false` keyword, so a boolean prints as 1/0.
            Lit::Bool(b) => write!(out, "{}", if *b { 1 } else { 0 })?,
            Lit::NullPtr => write!(out, "((void *)0)")?,
            Lit::Float { value, bits } => {
                if !value.is_finite() {
                    return Err(fmt::Error);
                }
                match bits {
                    32 => write!(out, "({value:?}f)")?,
                    64 => write!(out, "({value:?})")?,
                    _ => return Err(fmt::Error),
                }
            }
            // `void` has no value spelling: a void expression only ever appears as an
            // `Eval`, where the statement line prints the `;` around it.
            Lit::Void => (),
        }
        Ok(())
    }

    fn emit_unary_op(&self, expr: &UnaryExpr, out: &mut impl Write) -> fmt::Result {
        match expr.op {
            UnOp::Not => {
                write!(out, "!")?;
                self.operand(&expr.arg, UNARY, false, out)?;
            }
            UnOp::AddrOf => {
                write!(out, "(&")?;
                self.operand(&expr.arg, UNARY, false, out)?;
                write!(out, ")")?;
            }
            // In C a variable is already the cell, so reading one prints its name, and a
            // cell behind an index or a member access is already dereferenced.
            UnOp::ValuAt => match expr.arg.as_ref() {
                Expr::Var(v) => write!(out, "{}", v.name)?,
                element @ (Expr::Index(_) | Expr::Field(_)) => {
                    self.emit_expr(element, out)?;
                }
                other => {
                    write!(out, "(*")?;
                    self.operand(other, UNARY, false, out)?;
                    write!(out, ")")?;
                }
            },
        }
        Ok(())
    }

    /// `And`/`Or` on booleans print as the logical operators, which is what the source
    /// meant; on other widths they are the bitwise ones.
    fn emit_binary_op(&self, expr: &BinaryExpr, out: &mut impl Write) -> fmt::Result {
        if expr.op == BinOp::FRem {
            write!(out, "fmod(")?;
            self.emit_expr(&expr.arg1, out)?;
            write!(out, ", ")?;
            self.emit_expr(&expr.arg2, out)?;
            write!(out, ")")?;
            return Ok(());
        }

        let bools = is_bool(&expr.arg1) && is_bool(&expr.arg2);
        let (sym, prec) = self.binary_symbol(&expr.op, bools);

        // LLVM integer types carry no signedness, so an operation that is unsigned by
        // definition has to say so.
        let casts = matches!(
            expr.op,
            BinOp::UDiv | BinOp::URem | BinOp::LShr | BinOp::Shl
        );
        if casts {
            let u = unsigned_type(int_bits(&expr.arg1.ty()))?;
            write!(out, "(({})", u)?;
            self.operand(&expr.arg1, CAST, false, out)?;
            write!(out, "{sym}")?;
            self.operand(&expr.arg2, prec, true, out)?;
            write!(out, ")")?;
        } else {
            self.operand(&expr.arg1, prec, false, out)?;
            write!(out, "{sym}")?;
            self.operand(&expr.arg2, prec, true, out)?;
        }
        Ok(())
    }

    fn emit_cmp(&self, expr: &CmpExpr, out: &mut impl Write) -> fmt::Result {
        // A comparison prints wrapped, so it can never be regrouped by what surrounds it.
        match expr.pred {
            Cmp::Float(FloatCmp::False) => {
                write!(out, "(0)")?;
                return Ok(());
            }
            Cmp::Float(FloatCmp::True) => {
                write!(out, "(1)")?;
                return Ok(());
            }
            Cmp::Float(FloatCmp::Ord) => {
                write!(out, "(")?;
                self.isnan(&expr.arg1, out)?;
                write!(out, " && ")?;
                self.isnan(&expr.arg2, out)?;
                write!(out, ")")?;
                return Ok(());
            }
            Cmp::Float(FloatCmp::Uno) => {
                write!(out, "(")?;
                self.isnan(&expr.arg1, out)?;
                write!(out, " || ")?;
                self.isnan(&expr.arg2, out)?;
                write!(out, ")")?;
                return Ok(());
            }
            _ => (),
        }

        // C's relational operators read the ordered family, so an unordered predicate
        // needs its NaN case spelled out before the comparison.
        let unordered = matches!(
            expr.pred,
            Cmp::Float(
                FloatCmp::Ueq
                    | FloatCmp::Une
                    | FloatCmp::Ult
                    | FloatCmp::Ule
                    | FloatCmp::Ugt
                    | FloatCmp::Uge
            )
        );
        let unsigned = matches!(
            expr.pred,
            Cmp::Int(IntCmp::Ult | IntCmp::Ule | IntCmp::Ugt | IntCmp::Uge)
        );

        write!(out, "(")?;
        if unordered {
            self.isnan(&expr.arg1, out)?;
            write!(out, " || ")?;
            self.isnan(&expr.arg2, out)?;
            write!(out, " || ")?;
        }
        let sym = self.cmp_symbol(&expr.pred);
        if unsigned {
            let u = unsigned_type(int_bits(&expr.arg1.ty()))?;
            write!(out, "({u})")?;
            self.operand(&expr.arg1, CAST, false, out)?;
            write!(out, " {sym} ")?;
            write!(out, "({u})")?;
            self.operand(&expr.arg2, CAST, false, out)?;
        } else {
            self.operand(&expr.arg1, CAST, false, out)?;
            write!(out, " {sym} ")?;
            self.operand(&expr.arg2, CAST, false, out)?;
        }
        write!(out, ")")?;
        Ok(())
    }

    fn emit_call(&self, expr: &CallExpr, out: &mut impl Write) -> fmt::Result {
        write!(out, "{}(", expr.name)?;
        for (i, arg) in expr.args.iter().enumerate() {
            if i > 0 {
                write!(out, ", ")?;
            }
            self.emit_expr(arg, out)?;
        }
        write!(out, ")")?;
        Ok(())
    }

    fn emit_index(&self, expr: &IndexExpr, out: &mut impl Write) -> fmt::Result {
        // The brackets group their own content, so only the base can need parens.
        self.operand(&expr.base, POSTFIX, false, out)?;
        write!(out, "[")?;
        self.emit_expr(&expr.index, out)?;
        write!(out, "]")?;
        Ok(())
    }

    fn emit_field(&self, expr: &FieldExpr, out: &mut impl Write) -> fmt::Result {
        self.operand(&expr.base, POSTFIX, false, out)?;
        // Recovery reads a member through the cell, so the base is the struct value; only
        // a pointer the inference proved needs `->`.
        let arrow = matches!(&expr.base.ty(), Ty::Ptr(_));
        write!(out, "{}{}", if arrow { "->" } else { "." }, expr.name)?;
        Ok(())
    }

    fn emit_cast(&self, expr: &CastExpr, out: &mut impl Write) -> fmt::Result {
        let dtype = refine_signedness(&expr.kind, &expr.dtype);
        write!(out, "({})", Self::type_name(&dtype)?)?;
        self.operand(&expr.data, CAST, false, out)?;
        Ok(())
    }

    /// C has no closure node, so one that reaches here is a middle-end contract:
    /// `allows_closures()` is false and the target must rewrite it into a deferred record
    /// before emission.
    fn emit_closure(&self, expr: &Expr, out: &mut impl Write) -> fmt::Result {
        let _ = (expr, out);
        Err(fmt::Error)
    }
}

impl StmtEmitter for CLanguage {
    fn emit_stmt(&self, stmt: &Stmt, out: &mut impl Write) -> fmt::Result {
        match stmt {
            Stmt::If(i) => self.emit_if(i, out),
            Stmt::Loop(i) => self.emit_loop(i, out),
            Stmt::Ret(i) => self.emit_return(i, out),
            Stmt::Switch(i) => self.emit_switch(i, out),
            Stmt::Let(i) => self.emit_assignment(i, out),
            Stmt::Eval(i) => self.emit_eval(i, out),
            Stmt::Break => self.emit_break(stmt, out),
            Stmt::Continue => self.emit_continue(stmt, out),
            Stmt::Goto(i) => self.emit_goto(i, out),
            Stmt::Label(i) => self.emit_label(i, out),
            Stmt::Invoke(i) => self.emit_invoke(i, out),
            Stmt::TryCatch(i) => self.emit_try_catch(i, out),
            Stmt::Unreachable => write!(out, "__builtin_unreachable"),
            // A structured body must not still hold a raw IR branch; the capability check
            // reports it, and this arm is here so the coverage is complete.
            Stmt::Branch(_) => Err(fmt::Error),
        }
    }

    fn emit_block(&self, stmts: &[Stmt], out: &mut impl Write) -> fmt::Result {
        writeln!(out, "{{")?;
        self.enter();
        self.lines(stmts, out)?;
        self.leave();
        self.indent(out)?;
        write!(out, "}}")?;
        Ok(())
    }

    fn emit_if(&self, stmt: &IfStmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "if (")?;
        self.emit_expr(&stmt.cond, out)?;
        write!(out, ") ")?;
        self.emit_block(&stmt.then_stmts, out)?;
        // C's `else` is optional, so an empty arm is not printed at all.
        if !stmt.else_stmts.is_empty() {
            write!(out, " else ")?;
            self.emit_block(&stmt.else_stmts, out)?;
        }
        Ok(())
    }

    fn emit_loop(&self, stmt: &LoopStmt, out: &mut impl Write) -> fmt::Result {
        // `test_block`, `header` and `latch` name the node this shape was read from, so a
        // loop can be checked back against its graph; they have no C spelling.
        if let LoopKind::Counted = stmt.kind
            && let Some(ind) = &stmt.induction
        {
            // `init` is the value that reaches the guard on the entry edge: the
            // assignment itself is a statement outside the loop, so printing it in the
            // header would run it a second time. `step` is the update on the way back,
            // and recovery keeps that latch statement in the body, so the header clause
            // is only printed when the body does not carry it.
            write!(out, "for (; ")?;
            if let Some(guard) = &stmt.guard {
                self.emit_expr(guard, out)?;
            }
            write!(out, "; ")?;
            if let Some(step) = &ind.step
                && !Self::carries_step(&stmt.body, &ind.name, step)
            {
                write!(out, "{} = ", ind.name)?;
                self.emit_expr(step, out)?;
            }
            write!(out, ") ")?;
            return self.emit_block(&stmt.body, out);
        }

        // A node that does not read its guard keeps the test in the body, so the C form is
        // an unguarded loop.
        let guard_here = stmt.guard_at_node && stmt.guard.is_some();

        if stmt.kind == LoopKind::PostTest {
            write!(out, "do ")?;
            self.emit_block(&stmt.body, out)?;
            write!(out, " while (")?;
            if guard_here {
                self.emit_expr(stmt.guard.as_ref().unwrap(), out)?;
            } else {
                write!(out, "1")?;
            }
            write!(out, ")")?;
            // The `;` is part of the do/while shape, not of the statement line.
            write!(out, ";")?;
            return Ok(());
        }

        write!(out, "while (")?;
        if guard_here {
            self.emit_expr(stmt.guard.as_ref().unwrap(), out)?;
        } else {
            write!(out, "1")?;
        }
        write!(out, ") ")?;
        self.emit_block(&stmt.body, out)?;
        Ok(())
    }

    fn emit_switch(&self, stmt: &SwitchStmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "switch (")?;
        self.emit_expr(&stmt.value, out)?;
        writeln!(out, ") {{")?;
        self.enter();
        for (case, body) in &stmt.cases {
            self.indent(out)?;
            write!(out, "case ")?;
            self.emit_literal(case, out)?;
            writeln!(out, ":")?;
            // A case's body is one level below the label it belongs to.
            self.enter();
            self.lines(body, out)?;
            self.leave();
        }
        if !stmt.default.is_empty() {
            self.indent(out)?;
            writeln!(out, "default:")?;
            self.enter();
            self.lines(&stmt.default, out)?;
            self.leave();
        }
        self.leave();
        self.indent(out)?;
        write!(out, "}}")?;
        Ok(())
    }

    fn emit_return(&self, stmt: &RetStmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "return")?;
        if let Some(value) = &stmt.value {
            write!(out, " ")?;
            self.emit_expr(value, out)?;
        }
        Ok(())
    }

    fn emit_assignment(&self, expr: &LetStmt, out: &mut impl Write) -> fmt::Result {
        // A store target is the cell itself, so `AddrOf(name)` prints as `name`.
        match expr.dest.as_ref() {
            Expr::UnaryOp(u) if u.op == UnOp::AddrOf => match u.arg.as_ref() {
                Expr::Var(v) => write!(out, "{}", v.name)?,
                cell => self.emit_expr(cell, out)?,
            },
            dest => self.emit_expr(dest, out)?,
        }
        write!(out, " = ")?;
        self.emit_expr(&expr.src, out)?;
        Ok(())
    }

    fn emit_eval(&self, expr: &Expr, out: &mut impl Write) -> fmt::Result {
        self.emit_expr(expr, out)?;
        Ok(())
    }

    fn emit_label(&self, stmt: &LabelStmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "{}:", stmt.name)?;
        Ok(())
    }

    fn emit_goto(&self, stmt: &GotoStmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "goto {}", stmt.target)?;
        Ok(())
    }

    fn emit_break(&self, _stmt: &Stmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "break")?;
        Ok(())
    }

    fn emit_continue(&self, _stmt: &Stmt, out: &mut impl Write) -> fmt::Result {
        write!(out, "continue")?;
        Ok(())
    }

    /// C has no exception handling, so a `TryCatch` that reaches here is a middle-end
    /// contract, not a C spelling: `allows_exceptions()` is false and the target must
    /// lower the node to error-code propagation before emission.
    fn emit_try_catch(&self, stmt: &TryCatchStmt, out: &mut impl Write) -> fmt::Result {
        let _ = (stmt, out);
        Err(fmt::Error)
    }

    /// Likewise an `invoke` arm: without `allows_unwind_fork()` there is no C statement
    /// that can carry a normal arm plus an exception arm.
    fn emit_invoke(&self, stmt: &InvokeStmt, out: &mut impl Write) -> fmt::Result {
        let _ = (stmt, out);
        Err(fmt::Error)
    }

    /// These three have no HIR node, so nothing can dispatch to them; they answer as
    /// unsupported so the contract is visible from the file.
    fn emit_thread(&self, stmt: &Stmt, out: &mut impl Write) -> fmt::Result {
        let _ = (stmt, out);
        Err(fmt::Error)
    }

    fn emit_mutex(&self, stmt: &Stmt, out: &mut impl Write) -> fmt::Result {
        let _ = (stmt, out);
        Err(fmt::Error)
    }

    fn emit_atomic(&self, expr: &Expr, out: &mut impl Write) -> fmt::Result {
        let _ = (expr, out);
        Err(fmt::Error)
    }
}

impl LowerTarget for CLanguage {
    fn name(&self) -> &str {
        "C"
    }

    // What this backend implements, so the middle-end need not rewrite it away.
    fn allows_switch(&self) -> bool {
        true
    }
    fn allows_goto(&self) -> bool {
        true
    }
    fn allows_raw_pointers(&self) -> bool {
        true
    }
    fn allows_multiple_return(&self) -> bool {
        true
    }
}

impl Language for CLanguage {
    /// Entry point of the emit chain: the header, the struct definitions in the order C
    /// needs them, the prototypes, then each function.
    fn emit_module(&self, module: &Module, out: &mut impl Write) -> fmt::Result {
        self.depth.set(0);
        writeln!(out, "/* generated by lltp (sample C backend) */")?;
        // `fmod` and `isnan` are what the `frem` and unordered-predicate arms need.
        writeln!(out, "#include <stdint.h>")?;
        writeln!(out, "#include <math.h>")?;
        writeln!(out)?;

        let mut structs: Vec<&StructTy> = Vec::new();
        for f in &module.funcs {
            for (_, ty) in &f.locals {
                Self::collect_structs(ty, &mut structs);
            }
            for p in &f.sig.params {
                Self::collect_structs(&p.ty, &mut structs);
            }
        }
        for s in &structs {
            writeln!(out, "struct {} {{", s.name)?;
            self.enter();
            for (field, ty) in &s.fields {
                self.indent(out)?;
                self.decl(ty, field, out)?;
                writeln!(out, ";")?;
            }
            self.leave();
            writeln!(out, "}};")?;
            writeln!(out)?;
        }

        for d in &module.decls {
            // `llvm.*` intrinsics have no source-level declaration.
            if !d.name.starts_with("llvm.") {
                self.proto(d, false, out)?;
                writeln!(out, ";")?;
            }
        }
        for f in &module.funcs {
            self.proto(&f.sig, true, out)?;
            writeln!(out, ";")?;
        }
        writeln!(out)?;

        for f in &module.funcs {
            self.emit_function(f, out)?;
            writeln!(out)?;
        }
        Ok(())
    }

    fn emit_ty(&self, ty: &Ty, out: &mut impl Write) -> fmt::Result {
        write!(out, "{}", Self::type_name(ty)?)?;
        Ok(())
    }

    fn emit_function(&self, func: &Function, out: &mut impl Write) -> fmt::Result {
        self.depth.set(0);
        self.proto(&func.sig, true, out)?;
        writeln!(out, " {{")?;

        // Every slot and every instruction result is declared at function top: a `Stmt::Let`
        // is an assignment, not a declaration, so a branch must not be able to jump over an
        // initialization.
        self.enter();
        for (name, ty) in &func.locals {
            self.indent(out)?;
            self.decl(ty, name, out)?;
            writeln!(out, ";")?;
        }
        self.lines(&func.body, out)?;
        self.leave();

        writeln!(out, "}}")?;
        Ok(())
    }

    /// C expresses `switch`, `goto` and labels, raw pointers and multiple returns, so
    /// this backend needs no structural pass; the pass list is empty by design.
    fn pipeline(&self) -> Vec<Box<dyn crate::passes::Lowering>> {
        Vec::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::Param;
    use crate::hir::cfg::Cfg;
    use crate::hir::stmt::{BranchStmt, InductionVar};

    const I32: Ty = Ty::Int(32, true);

    fn new() -> CLanguage {
        CLanguage::new()
    }

    fn expr(e: &Expr) -> String {
        let mut out = String::new();
        new().emit_expr(e, &mut out).expect("expression");
        out
    }

    /// A statement as the statement layer prints it: node, terminator, newline.
    fn line(stmt: &Stmt) -> String {
        let mut out = String::new();
        new().line(stmt, &mut out).expect("statement");
        out
    }

    fn stmt(s: &Stmt) -> String {
        let mut out = String::new();
        new().emit_stmt(s, &mut out).expect("statement");
        out
    }

    fn block(stmts: &[Stmt]) -> String {
        let mut out = String::new();
        new().emit_block(stmts, &mut out).expect("block");
        out
    }

    fn ty(t: &Ty) -> String {
        let mut out = String::new();
        new().emit_ty(t, &mut out).expect("type");
        out
    }

    fn decl_line(t: &Ty, name: &str) -> String {
        let mut out = String::new();
        let b = new();
        b.depth.set(1);
        b.indent(&mut out).expect("indent");
        b.decl(t, name, &mut out).expect("declaration");
        writeln!(out, ";").expect("newline");
        out
    }

    fn var(name: &str) -> Expr {
        Expr::var(name, I32)
    }

    fn flag(name: &str) -> Expr {
        Expr::var(name, Ty::Bool)
    }

    fn int(value: u64) -> Expr {
        Expr::int(value, 32, true)
    }

    fn lit(value: u64) -> Lit {
        Lit::Int {
            value,
            bits: 32,
            signed: true,
        }
    }

    fn binding(dest: &str, src: Expr) -> Stmt {
        Stmt::let_binding(var(dest), src)
    }

    #[test]
    fn the_statement_layer_owns_the_terminator() {
        // An emitter prints its node only.
        assert_eq!(stmt(&Stmt::ret(int(0))), "return ((int32_t)0LL)");
        assert_eq!(line(&Stmt::ret(int(0))), "return ((int32_t)0LL);\n");
        assert_eq!(line(&binding("x", int(1))), "x = ((int32_t)1LL);\n");
        assert_eq!(line(&Stmt::Break), "break;\n");
        assert_eq!(line(&Stmt::Continue), "continue;\n");
        assert_eq!(
            line(&Stmt::Goto(GotoStmt {
                target: "end".to_string(),
            })),
            "goto end;\n"
        );
        // A label is not an expression statement: nothing follows it.
        assert_eq!(
            line(&Stmt::Label(LabelStmt {
                name: "loop".to_string(),
            })),
            "loop:\n"
        );
        assert_eq!(line(&Stmt::Unreachable), "__builtin_unreachable;\n");
        // A void call is an expression statement, so the `;` comes from the line.
        assert_eq!(
            line(&Stmt::Eval(Expr::Call(CallExpr {
                name: "f".to_string(),
                args: Vec::new(),
            }))),
            "f();\n"
        );
    }

    #[test]
    fn indentation_is_depth_aware() {
        let stmts = [
            binding("x", int(1)),
            Stmt::if_then_else(flag("f"), vec![Stmt::Break], vec![Stmt::Continue]),
        ];
        assert_eq!(
            block(&stmts),
            "{\n\tx = ((int32_t)1LL);\n\tif (f) {\n\t\tbreak;\n\t} else {\n\t\tcontinue;\n\t}\n}"
        );
        // A block with nothing in it is still a block.
        assert_eq!(block(&[]), "{\n}");
        // An empty `else` arm is not printed at all.
        assert_eq!(
            stmt(&Stmt::if_then_else(
                flag("f"),
                vec![Stmt::Break],
                Vec::new()
            )),
            "if (f) {\n\tbreak;\n}"
        );
    }

    #[test]
    fn each_loop_kind_uses_its_own_shape() {
        let guarded = loop_stmt(
            LoopKind::PreTest,
            Some(flag("f")),
            true,
            None,
            vec![Stmt::Break],
        );
        assert_eq!(stmt(&guarded), "while (f) {\n\tbreak;\n}");

        let post = loop_stmt(
            LoopKind::PostTest,
            Some(flag("f")),
            true,
            None,
            vec![Stmt::Break],
        );
        // The `;` here is part of the do/while shape, not of the statement line.
        assert_eq!(stmt(&post), "do {\n\tbreak;\n} while (f);");

        // A node that does not read its guard keeps the test inside the body.
        let untested = loop_stmt(
            LoopKind::Unconditional,
            None,
            false,
            None,
            vec![Stmt::Break],
        );
        assert_eq!(stmt(&untested), "while (1) {\n\tbreak;\n}");

        // The induction clauses are facts about the graph, and recovery keeps the latch
        // assignment in the body, so the header must not print it again.
        let step = Expr::binary(BinOp::Add, var("i"), int(1));
        let counted = loop_stmt(
            LoopKind::Counted,
            Some(Expr::cmp(Cmp::Int(IntCmp::Slt), var("i"), int(4))),
            true,
            Some(InductionVar {
                name: "i".to_string(),
                init: Some(int(0)),
                step: Some(step.clone()),
            }),
            vec![Stmt::let_binding(var("i"), step.clone())],
        );
        assert_eq!(
            stmt(&counted),
            "for (; (i < ((int32_t)4LL)); ) {\n\ti = i + ((int32_t)1LL);\n}"
        );

        // When the body does not carry the step, the header has to.
        let header_only = loop_stmt(
            LoopKind::Counted,
            Some(Expr::cmp(Cmp::Int(IntCmp::Slt), var("i"), int(4))),
            true,
            Some(InductionVar {
                name: "i".to_string(),
                init: Some(int(0)),
                step: Some(step),
            }),
            vec![Stmt::Break],
        );
        assert_eq!(
            stmt(&header_only),
            "for (; (i < ((int32_t)4LL)); i = i + ((int32_t)1LL)) {\n\tbreak;\n}"
        );
    }

    fn loop_stmt(
        kind: LoopKind,
        guard: Option<Expr>,
        guard_at_node: bool,
        induction: Option<InductionVar>,
        body: Vec<Stmt>,
    ) -> Stmt {
        Stmt::Loop(LoopStmt {
            kind,
            guard,
            test_block: None,
            guard_at_node,
            latch: None,
            header: None,
            induction,
            body,
        })
    }

    #[test]
    fn switch_prints_its_cases_and_its_default() {
        let sw = Stmt::Switch(SwitchStmt {
            value: var("x"),
            cases: vec![(lit(1), vec![Stmt::ret(int(10))])],
            default: vec![Stmt::ret(int(30))],
        });
        assert_eq!(
            stmt(&sw),
            "switch (x) {\n\tcase ((int32_t)1LL):\n\t\treturn ((int32_t)10LL);\n\tdefault:\n\t\treturn ((int32_t)30LL);\n}"
        );
    }

    #[test]
    fn operands_are_grouped_only_where_precedence_needs_it() {
        assert_eq!(
            expr(&Expr::binary(BinOp::And, eq(var("a"), int(1)), flag("b"))),
            "(a == ((int32_t)1LL)) && b"
        );
        assert_eq!(
            expr(&Expr::negate(eq(var("a"), int(1)))),
            "!(a == ((int32_t)1LL))"
        );
        // Left-associative: the right side of a same-precedence pair has to be grouped.
        assert_eq!(
            expr(&Expr::binary(
                BinOp::Sub,
                var("a"),
                Expr::binary(BinOp::Sub, var("b"), var("c")),
            )),
            "a - (b - c)"
        );
        assert_eq!(
            expr(&Expr::binary(
                BinOp::Sub,
                Expr::binary(BinOp::Sub, var("a"), var("b")),
                var("c"),
            )),
            "a - b - c"
        );
        // A boolean pair prints as the logical operator, which is what the source meant.
        assert_eq!(
            expr(&Expr::binary(BinOp::Or, flag("p"), flag("q"))),
            "p || q"
        );
        assert_eq!(expr(&Expr::binary(BinOp::Or, var("p"), var("q"))), "p | q");
        // The unsigned forms print themselves wrapped, so their cast cannot be regrouped.
        assert_eq!(
            expr(&Expr::binary(BinOp::URem, var("a"), int(2))),
            "((uint32_t)a % ((int32_t)2LL))"
        );
    }

    fn eq(l: Expr, r: Expr) -> Expr {
        Expr::cmp(Cmp::Int(IntCmp::Eq), l, r)
    }

    #[test]
    fn literals_keep_the_sign_and_the_width() {
        // `value` is the sign-extended constant held in a `u64`, so a negative constant
        // has to be read back as `i64`.
        assert_eq!(
            expr(&Expr::int(-(2i64) as u64, 32, true)),
            "((int32_t)-2LL)"
        );
        assert_eq!(expr(&Expr::int(7, 32, false)), "((uint32_t)7ULL)");
        assert_eq!(expr(&Expr::bool(true)), "1");
        assert_eq!(expr(&Expr::bool(false)), "0");
        assert_eq!(expr(&Expr::Literal(Lit::NullPtr)), "((void *)0)");
        assert_eq!(
            expr(&Expr::Literal(Lit::Float {
                bits: 32,
                value: 1.5,
            })),
            "(1.5f)"
        );
        // A void expression has no value spelling.
        assert_eq!(expr(&Expr::Literal(Lit::Void)), "");
    }

    #[test]
    fn comparisons_that_need_the_nan_case_are_written_out() {
        // C's `==` reads the ordered family, so `ueq` needs the guard.
        assert_eq!(
            expr(&Expr::cmp(Cmp::Float(FloatCmp::Ueq), var("a"), var("b"))),
            "(isnan(a) || isnan(b) || a == b)"
        );
        assert_eq!(
            expr(&Expr::cmp(Cmp::Float(FloatCmp::Oeq), var("a"), var("b"))),
            "(a == b)"
        );
        assert_eq!(
            expr(&Expr::cmp(Cmp::Float(FloatCmp::Ord), var("a"), var("b"))),
            "(isnan(a) && isnan(b))"
        );
        assert_eq!(
            expr(&Expr::cmp(Cmp::Float(FloatCmp::False), var("a"), var("b"))),
            "(0)"
        );
        // `frem` has no C operator.
        assert_eq!(
            expr(&Expr::binary(BinOp::FRem, var("a"), var("b"))),
            "fmod(a, b)"
        );
    }

    #[test]
    fn calls_and_places() {
        assert_eq!(
            expr(&Expr::Call(CallExpr {
                name: "puts".to_string(),
                args: vec![var("x"), int(1)],
            })),
            "puts(x, ((int32_t)1LL))"
        );
        assert_eq!(
            expr(&Expr::Index(IndexExpr {
                base: Box::new(var("arr")),
                index: Box::new(Expr::binary(BinOp::Add, var("i"), int(1))),
            })),
            "arr[i + ((int32_t)1LL)]"
        );
        // Recovery reads a member through the cell, so a struct value uses `.`; only a
        // pointee the inference proved uses `->`.
        let pointee = Ty::Struct(Box::new(StructTy {
            name: "P".to_string(),
            fields: vec![("f0".to_string(), I32)],
        }));
        assert_eq!(
            expr(&Expr::Field(FieldExpr {
                base: Box::new(Expr::var("p", pointee.clone())),
                name: "f0".to_string(),
            })),
            "p.f0"
        );
        assert_eq!(
            expr(&Expr::Field(FieldExpr {
                base: Box::new(Expr::var("p", Ty::Ptr(Box::new(pointee)))),
                name: "f0".to_string(),
            })),
            "p->f0"
        );
        // A store target is the cell itself.
        assert_eq!(
            stmt(&Stmt::let_binding(
                Expr::unary(UnOp::AddrOf, var("p")),
                int(3),
            )),
            "p = ((int32_t)3LL)"
        );
        assert_eq!(
            expr(&Expr::unary(
                UnOp::ValuAt,
                Expr::var("p", Ty::unresolved_ptr())
            )),
            "p"
        );
        assert_eq!(expr(&Expr::Nop), "");
    }

    #[test]
    fn casts_report_the_signedness_the_kind_proves() {
        assert_eq!(
            expr(&Expr::Cast(CastExpr {
                data: Box::new(flag("b")),
                dtype: I32,
                kind: CastKind::ZExt,
            })),
            "(uint32_t)b"
        );
        assert_eq!(
            expr(&Expr::Cast(CastExpr {
                data: Box::new(var("a")),
                dtype: Ty::Int(64, true),
                kind: CastKind::SExt,
            })),
            "(int64_t)a"
        );
    }

    #[test]
    fn types_that_have_no_cast_spelling_print_through_a_declaration() {
        assert_eq!(ty(&I32), "int32_t");
        assert_eq!(ty(&Ty::Bool), "_Bool");
        assert_eq!(ty(&Ty::Float(64)), "double");
        assert_eq!(ty(&Ty::unresolved_ptr()), "void *");
        assert_eq!(
            ty(&Ty::Ptr(Box::new(Ty::Struct(Box::new(StructTy {
                name: "P".to_string(),
                fields: Vec::new(),
            }))))),
            "struct P *"
        );
        // An array's length belongs to the declarator, and an `Opaque` is a type the
        // pipeline already knows it cannot express.
        assert!(
            new()
                .emit_ty(&Ty::Array(Box::new(I32), 4), &mut String::new())
                .is_err()
        );
        assert!(
            new()
                .emit_ty(
                    &Ty::Opaque("Unsupported type".to_string()),
                    &mut String::new()
                )
                .is_err()
        );
        assert_eq!(
            decl_line(&Ty::Array(Box::new(I32), 4), "arr"),
            "\tint32_t arr[4];\n"
        );
    }

    #[test]
    fn a_function_prints_its_signature_its_declarations_and_its_body() {
        let func = Function {
            sig: FnSig {
                name: "main".to_string(),
                params: vec![Param {
                    name: "argc".to_string(),
                    ty: I32,
                }],
                ret: I32,
                variadic: true,
            },
            locals: vec![("arr".to_string(), Ty::Array(Box::new(I32), 2))],
            cfg: Cfg::default(),
            body: vec![
                Stmt::ret(int(0)),
                Stmt::if_then_else(flag("f"), vec![Stmt::Break], Vec::new()),
            ],
        };
        let mut out = String::new();
        new().emit_function(&func, &mut out).expect("function");
        assert_eq!(
            out,
            "int32_t main(int32_t argc, ...) {\n\tint32_t arr[2];\n\treturn ((int32_t)0LL);\n\tif (f) {\n\t\tbreak;\n\t}\n}\n"
        );

        let mut empty = String::new();
        new()
            .emit_function(
                &Function::new("f", Vec::new(), Ty::Void, Cfg::default()),
                &mut empty,
            )
            .expect("function");
        // No parameters is `void` in C, not an empty list.
        assert_eq!(empty, "void f(void) {\n}\n");

        let mut named = String::new();
        new()
            .emit_function(
                &Function {
                    sig: FnSig {
                        name: "f".to_string(),
                        params: Vec::new(),
                        ret: I32,
                        variadic: false,
                    },
                    locals: Vec::new(),
                    cfg: Cfg::default(),
                    body: vec![Stmt::ret(int(1)), Stmt::ret(int(2))],
                },
                &mut named,
            )
            .expect("function");
        // C allows more than one return, so the flag is true and both are printed.
        assert_eq!(
            named,
            "int32_t f(void) {\n\treturn ((int32_t)1LL);\n\treturn ((int32_t)2LL);\n}\n"
        );
    }

    #[test]
    fn a_struct_is_defined_after_the_structs_it_contains() {
        let inner = Ty::Struct(Box::new(StructTy {
            name: "Inner".to_string(),
            fields: vec![("f0".to_string(), Ty::Array(Box::new(I32), 2))],
        }));
        let outer = Ty::Struct(Box::new(StructTy {
            name: "Outer".to_string(),
            fields: vec![("f0".to_string(), inner.clone())],
        }));
        let module = Module {
            decls: vec![FnSig {
                name: "puts".to_string(),
                params: vec![Param {
                    name: "s".to_string(),
                    ty: Ty::unresolved_ptr(),
                }],
                ret: I32,
                variadic: false,
            }],
            funcs: vec![Function {
                sig: FnSig {
                    name: "main".to_string(),
                    params: Vec::new(),
                    ret: I32,
                    variadic: false,
                },
                locals: vec![("o".to_string(), outer)],
                cfg: Cfg::default(),
                body: vec![Stmt::ret(int(0))],
            }],
        };
        let mut out = String::new();
        new().emit_module(&module, &mut out).expect("module");
        // `Outer` uses `Inner`, so `Inner` has to come first for C to accept it.
        let inner_pos = out.find("struct Inner").expect("inner");
        let outer_pos = out.find("struct Outer").expect("outer");
        assert!(inner_pos < outer_pos, "{out}");
        assert!(
            out.starts_with("/* generated by lltp (sample C backend) */\n#include <stdint.h>\n#include <math.h>\n"),
            "{out}"
        );
        // A declaration prints its parameters unnamed: C does not need a name there,
        // and the definition has one.
        assert!(out.contains("int32_t puts(void *);\n"), "{out}");
        assert!(
            out.contains("struct Inner {\n\tint32_t f0[2];\n};\n"),
            "{out}"
        );
        // `llvm.*` intrinsics have no source-level declaration.
        assert!(!out.contains("llvm."), "{out}");
    }

    /// The arms that answer as unsupported are the ones C cannot express, and the flags
    /// that keep them there.
    #[test]
    fn c_cannot_express_these_nodes() {
        let b = new();
        let mut out = String::new();

        // A structured body must not still hold a raw IR branch.
        assert!(
            b.emit_stmt(
                &Stmt::Branch(BranchStmt {
                    cond: None,
                    then_block: "x".to_string(),
                    else_block: None,
                }),
                &mut out
            )
            .is_err()
        );
        assert!(
            b.emit_stmt(
                &Stmt::TryCatch(TryCatchStmt {
                    try_body: Vec::new(),
                    catches: Vec::new(),
                    finally_body: None,
                }),
                &mut out
            )
            .is_err()
        );
        assert!(
            b.emit_stmt(
                &Stmt::Invoke(InvokeStmt {
                    callee: "f".to_string(),
                    args: Vec::new(),
                    normal: "n".to_string(),
                    catches: Vec::new(),
                }),
                &mut out
            )
            .is_err()
        );
        assert!(b.emit_closure(&Expr::Nop, &mut out).is_err());
        assert!(b.emit_thread(&Stmt::Break, &mut out).is_err());
        assert!(b.emit_mutex(&Stmt::Break, &mut out).is_err());
        assert!(b.emit_atomic(&Expr::Nop, &mut out).is_err());

        assert_eq!(b.name(), "C");
        assert!(b.allows_switch() && b.allows_goto() && b.allows_raw_pointers());
        assert!(b.allows_multiple_return());
        assert!(!b.allows_exceptions() && !b.allows_unwind_fork());
        assert!(b.pipeline().is_empty());
    }

    /// A non-finite float constant has no C spelling.
    #[test]
    fn an_infinite_float_reports_rather_than_prints_a_wrong_value() {
        let mut out = String::new();
        assert!(
            new()
                .emit_expr(
                    &Expr::Literal(Lit::Float {
                        bits: 64,
                        value: f64::INFINITY,
                    }),
                    &mut out
                )
                .is_err()
        );
    }
}
