use super::stmt::{LetStmt, RetStmt};
use crate::errors::{HirError, LowerError};
use crate::hir::expr::{CallExpr, CastExpr, VarExpr};
use crate::hir::func::{FnSig, Function};
use crate::hir::stmt::BranchStmt;
use crate::hir::{Block, Cfg, Expr, Param, Stmt, Ty};
use inkwell::basic_block::BasicBlock;
use inkwell::types::BasicTypeEnum;
use inkwell::values::{
    BasicValueEnum, FunctionValue, InstructionOpcode as Op, InstructionValue, Operand, PhiValue,
};
use std::collections::{HashMap, HashSet};

use super::expr::{FieldExpr, IndexExpr};
use super::op::{BinOp, CastKind, Cmp, FloatCmp, IntCmp, UnOp};

/// Recover one function through the canonical value-naming path: name every
/// value, translate each instruction, then run the variable-recovery passes over
/// the result. Exception-bearing IR goes to `hir::lowering::recover`, which is the
/// entry `hir::module` runs.
pub fn recover_function(
    f: &FunctionValue<'_>,
    reserved: &HashSet<String>,
) -> Result<Function, HirError> {
    let mut func = build(f, reserved).map_err(|detail| {
        HirError::from(LowerError::RecoverError {
            func: f.get_name().to_string_lossy().into_owned(),
            detail,
        })
    })?;
    super::promote::promote_slots(&mut func);
    super::coalesce::coalesce(&mut func);
    super::pointee::resolve_pointees(&mut func);
    Ok(func)
}

impl<'c> TryFrom<&FunctionValue<'c>> for Function {
    type Error = HirError;

    fn try_from(val: &FunctionValue<'c>) -> Result<Self, Self::Error> {
        let reserved: HashSet<String> =
            HashSet::from([val.get_name().to_string_lossy().into_owned()]);

        super::lowering::recover(val, &reserved)
    }
}

// ---------------------------------------------------------------------------
// naming
// ---------------------------------------------------------------------------

const C_KEYWORDS: &[&str] = &[
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
    "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "union", "unsigned", "void", "volatile", "while", "_Bool",
];

pub(crate) fn sanitize(raw: &str) -> String {
    let mut s: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if s.chars().next().is_none_or(|c| c.is_ascii_digit()) {
        s.insert(0, 'v');
    }
    if C_KEYWORDS.contains(&s.as_str()) {
        s.push('_');
    }
    s
}

pub(crate) struct Namer {
    used: HashSet<String>,
    next_tmp: usize,
}

impl Namer {
    pub(crate) fn new(reserved: &HashSet<String>) -> Self {
        Namer {
            used: reserved.clone(),
            next_tmp: 0,
        }
    }

    /// Unique C identifier derived from `hint`.
    pub(crate) fn value(&mut self, hint: &str) -> String {
        let base = if hint.is_empty() {
            let t = format!("t{}", self.next_tmp);
            self.next_tmp += 1;
            t
        } else {
            sanitize(hint)
        };
        if self.used.insert(base.clone()) {
            return base;
        }
        let mut n = 1;
        loop {
            let cand = format!("{base}_{n}");
            if self.used.insert(cand.clone()) {
                return cand;
            }
            n += 1;
        }
    }
}

/// The label a block gets in the recovered graph: sanitized, deduped, with a
/// positional fallback for anonymous blocks. Both graph builders must name a
/// block the same way or the same function yields two different graphs.
pub(crate) fn block_label(namer: &mut Namer, raw: &str, index: usize) -> String {
    let hint = if raw.is_empty() {
        format!("bb{index}")
    } else {
        raw.to_string()
    };
    namer.value(&hint)
}

pub(crate) fn value_name(v: &BasicValueEnum<'_>) -> String {
    match v {
        BasicValueEnum::IntValue(x) => x.get_name().to_string_lossy().into_owned(),
        BasicValueEnum::FloatValue(x) => x.get_name().to_string_lossy().into_owned(),
        BasicValueEnum::PointerValue(x) => x.get_name().to_string_lossy().into_owned(),
        _ => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anonymous_and_colliding_block_labels_are_disambiguated() {
        let mut namer = Namer::new(&HashSet::new());
        assert_eq!(block_label(&mut namer, "", 0), "bb0".to_string());
        // A real label that collides with the positional fallback gets a suffix.
        assert_eq!(block_label(&mut namer, "bb0", 1), "bb0_1".to_string());
        assert_eq!(block_label(&mut namer, "if.then", 2), "if_then".to_string());
    }
}

// ---------------------------------------------------------------------------
// recovery
// ---------------------------------------------------------------------------

pub fn sig_of(f: &FunctionValue<'_>) -> FnSig {
    let ft = f.get_type();
    FnSig {
        name: f.get_name().to_string_lossy().into_owned(),
        params: f
            .get_params()
            .iter()
            .map(|p| Param {
                name: value_name(p),
                ty: Ty::from(*p),
            })
            .collect(),
        ret: ft.get_return_type().map(Ty::from).unwrap_or(Ty::Void),
        variadic: ft.is_var_arg(),
    }
}

fn result_ty(inst: InstructionValue<'_>) -> Result<Ty, String> {
    let basic = BasicTypeEnum::try_from(inst.get_type()).map_err(|_| {
        format!(
            "result type of `{:?}` is not a first-class scalar",
            inst.get_opcode()
        )
    })?;
    Ok(Ty::from(basic))
}

fn alloca_ty(inst: InstructionValue<'_>) -> Result<Ty, String> {
    let t = inst.get_allocated_type().map_err(|e| e.to_string())?;
    Ok(Ty::from(t))
}

/// Phi result type. Only integer and float phis are lowered;
/// pointer and aggregate phis are rejected with a clean error.
fn phi_ty(inst: InstructionValue<'_>) -> Result<Ty, String> {
    let basic = BasicTypeEnum::try_from(inst.get_type())
        .map_err(|_| "phi of a non-first-class type is not supported".to_string())?;
    match basic {
        BasicTypeEnum::IntType(_) | BasicTypeEnum::FloatType(_) => Ok(Ty::from(basic)),
        _ => Err("phi of pointer/aggregate type is not supported yet".to_string()),
    }
}

/// Incoming `(dest, type, [(predecessor, value)])` for each phi of a block.
type PhiIn<'ctx> = Vec<(String, Ty, Vec<(BasicBlock<'ctx>, Expr)>)>;

/// The `(phi local, type, incoming value)` copies for the edge `from -> to`.
fn edge_copies<'ctx>(
    phis: &HashMap<BasicBlock<'ctx>, PhiIn<'ctx>>,
    from: BasicBlock<'ctx>,
    to: BasicBlock<'ctx>,
) -> Result<Vec<(String, Ty, Expr)>, String> {
    let mut out = Vec::new();
    for (dest, ty, incoming) in phis.get(&to).into_iter().flatten() {
        let (_, v) = incoming.iter().find(|(b, _)| *b == from).ok_or_else(|| {
            format!(
                "phi `{dest}` has no incoming value for block `{}`",
                from.get_name().to_string_lossy()
            )
        })?;
        out.push((dest.clone(), ty.clone(), v.clone()));
    }
    Ok(out)
}

/// Sequentialize one edge's parallel phi copies.
fn parallel_copy(
    copies: Vec<(String, Ty, Expr)>,
    vnames: &mut Namer,
    locals: &mut Vec<(String, Ty)>,
) -> Vec<Stmt> {
    let dests: HashSet<String> = copies.iter().map(|(d, _, _)| d.clone()).collect();
    let mut saves = Vec::new();
    let mut copy_stmts = Vec::new();
    for (dest, ty, src) in &copies {
        if let Expr::Var(VarExpr { name: n, .. }) = src
            && n == dest
        {
            continue;
        }
        let src = match src {
            Expr::Var(VarExpr {
                name: n,
                dtype: vty,
            }) if dests.contains(n) => {
                let tmp = vnames.value("phi_tmp");
                locals.push((tmp.clone(), vty.clone()));
                saves.push(assign(
                    Expr::Var(VarExpr {
                        name: tmp.clone(),
                        dtype: vty.clone(),
                    }),
                    src.clone(),
                ));
                Expr::Var(VarExpr {
                    name: tmp,
                    dtype: vty.clone(),
                })
            }
            other => other.clone(),
        };
        copy_stmts.push(assign(
            Expr::Var(VarExpr {
                name: dest.clone(),
                dtype: ty.clone(),
            }),
            src,
        ));
    }
    saves.extend(copy_stmts);
    saves
}

/// `dest = src` as a statement. `dest` is a place: a plain name, or
/// `AddrOf(name)` when it is a memory cell.
fn assign(dest: Expr, src: Expr) -> Stmt {
    Stmt::Let(LetStmt {
        dest: Box::new(dest),
        src: Box::new(src),
    })
}

#[derive(PartialEq)]
enum CallKind {
    Skip,
    Void,
    Value,
}

fn callee_name(inst: InstructionValue<'_>) -> Result<String, String> {
    let n = inst.get_num_operands();
    if n == 0 {
        return Err("call without operands".to_string());
    }
    match inst.get_operand(n - 1).and_then(|o| o.value()) {
        Some(BasicValueEnum::PointerValue(p)) if p.as_instruction().is_none() => {
            Ok(p.get_name().to_string_lossy().into_owned())
        }
        _ => Err("indirect calls are not supported yet".to_string()),
    }
}

fn call_kind(inst: InstructionValue<'_>) -> Result<CallKind, String> {
    if callee_name(inst)?.starts_with("llvm.dbg.") {
        Ok(CallKind::Skip)
    } else if inst.get_type().is_void_type() {
        Ok(CallKind::Void)
    } else {
        Ok(CallKind::Value)
    }
}

/// Does this instruction produce a named local?
fn defines_value(inst: InstructionValue<'_>) -> Result<bool, String> {
    match inst.get_opcode() {
        Op::Alloca
        | Op::Load
        | Op::ICmp
        | Op::FCmp
        | Op::Trunc
        | Op::ZExt
        | Op::SExt
        | Op::FPToUI
        | Op::FPToSI
        | Op::UIToFP
        | Op::SIToFP
        | Op::FPTrunc
        | Op::FPExt
        | Op::Phi => Ok(true),
        // A GEP names no local: a load or store folds it into its place.
        Op::Store | Op::Br | Op::Return | Op::Unreachable | Op::GetElementPtr => Ok(false),
        Op::Call => Ok(call_kind(inst)? == CallKind::Value),
        op if BinOp::from_opcode(op).is_some() => Ok(true),
        other => Err(format!("unsupported instruction `{other:?}`")),
    }
}

fn gep_unsupported() -> String {
    "unsupported getelementptr (only `array[index]` and `struct.field` on a local)".to_string()
}

struct Cx<'ctx> {
    names: HashMap<InstructionValue<'ctx>, String>,
    params: HashMap<String, String>,
    labels: HashMap<BasicBlock<'ctx>, String>,
    /// Recorded type of every named local, so a `VarExpr` carries the type the
    /// pass 1 named it with rather than re-deriving it from the operand.
    types: HashMap<String, Ty>,
}

impl<'ctx> Cx<'ctx> {
    fn name(&self, inst: InstructionValue<'ctx>) -> Result<String, String> {
        self.names
            .get(&inst)
            .cloned()
            .ok_or_else(|| format!("no name recorded for `{:?}`", inst.get_opcode()))
    }

    /// A reference to a recorded local.
    fn var(&self, name: &str) -> Expr {
        Expr::Var(VarExpr {
            name: name.to_string(),
            dtype: self.types.get(name).cloned().unwrap_or(Ty::Void),
        })
    }

    fn param(&self, raw: &str) -> Result<String, String> {
        self.params.get(raw).cloned().ok_or_else(|| {
            format!("operand `{raw}` is not an instruction, constant or parameter (a global?)")
        })
    }

    fn label(&self, op: Option<Operand<'ctx>>) -> Result<String, String> {
        let bb = op
            .and_then(|o| o.block())
            .ok_or("expected a block operand")?;
        self.labels
            .get(&bb)
            .cloned()
            .ok_or_else(|| "branch to an unknown block".to_string())
    }

    /// Pointer operand of a load/store: must be an alloca slot.
    fn slot(&self, op: Option<Operand<'ctx>>) -> Result<String, String> {
        if let Some(BasicValueEnum::PointerValue(p)) = op.and_then(|o| o.value())
            && let Some(inst) = p.as_instruction()
            && inst.get_opcode() == Op::Alloca
        {
            return self.name(inst);
        }
        Err(
            "memory access through a non-alloca pointer (GEP, global, loaded pointer) \
             is not supported yet"
                .to_string(),
        )
    }

    /// The place a load/store pointer names: an alloca slot, or one element of
    /// an array slot (`getelementptr [N x T], ptr %arr, i64 0, i64 %i`).
    fn place(&self, op: Option<Operand<'ctx>>) -> Result<Expr, String> {
        if let Some(BasicValueEnum::PointerValue(p)) = op.and_then(|o| o.value())
            && let Some(inst) = p.as_instruction()
            && inst.get_opcode() == Op::GetElementPtr
        {
            return self.element(inst);
        }
        self.slot(op).map(|s| self.var(&s))
    }

    /// `arr[i]` or `s.field` for a GEP straight into a local array or struct.
    fn element(&self, gep: InstructionValue<'ctx>) -> Result<Expr, String> {
        let base = match gep.get_operand(0).and_then(|o| o.value()) {
            Some(BasicValueEnum::PointerValue(p)) => {
                p.as_instruction().filter(|i| i.get_opcode() == Op::Alloca)
            }
            _ => None,
        }
        .ok_or_else(gep_unsupported)?;
        let name = self.name(base)?;
        let first_is_zero = matches!(
            gep.get_operand(1).and_then(|o| o.value()),
            Some(BasicValueEnum::IntValue(i))
                if i.is_const() && i.get_sign_extended_constant() == Some(0)
        );
        if gep.get_num_operands() != 3 || !first_is_zero {
            return Err(gep_unsupported());
        }
        let base = Box::new(self.var(&name));
        match self.types.get(&name) {
            Some(Ty::Array(..)) => Ok(Expr::Index(IndexExpr {
                base,
                index: Box::new(self.val(gep.get_operand(2))?),
            })),
            Some(Ty::Struct(s)) => {
                let Some(BasicValueEnum::IntValue(k)) = gep.get_operand(2).and_then(|o| o.value())
                else {
                    return Err(gep_unsupported());
                };
                let field = k
                    .get_zero_extended_constant()
                    .and_then(|k| s.fields.get(k as usize))
                    .ok_or_else(gep_unsupported)?;
                Ok(Expr::Field(FieldExpr {
                    base,
                    name: field.0.clone(),
                }))
            }
            _ => Err(gep_unsupported()),
        }
    }

    fn val(&self, op: Option<Operand<'ctx>>) -> Result<Expr, String> {
        let bve = op
            .and_then(|o| o.value())
            .ok_or("missing or non-value operand")?;
        match bve {
            BasicValueEnum::IntValue(i) => {
                if let Some(inst) = i.as_instruction() {
                    Ok(Expr::Var(VarExpr {
                        name: self.name(inst)?,
                        dtype: Ty::from(bve),
                    }))
                } else if i.is_const() {
                    let bits = i.get_type().get_bit_width() as usize;
                    let value = i
                        .get_sign_extended_constant()
                        .ok_or("integer constant wider than 64 bits")?;
                    Ok(Expr::Literal(super::Lit::Int {
                        value: value as u64,
                        bits,
                        signed: true,
                    }))
                } else {
                    let raw = i.get_name().to_string_lossy().into_owned();
                    Ok(Expr::Var(VarExpr {
                        name: self.param(&raw)?,
                        dtype: Ty::from(bve),
                    }))
                }
            }
            BasicValueEnum::FloatValue(f) => {
                if let Some(inst) = f.as_instruction() {
                    Ok(Expr::Var(VarExpr {
                        name: self.name(inst)?,
                        dtype: Ty::from(bve),
                    }))
                } else if f.is_const() {
                    let bits = f.get_type().get_bit_width() as usize;
                    let (value, _lossy) = f.get_constant().ok_or("unreadable float constant")?;
                    Ok(Expr::Literal(super::Lit::Float { bits, value }))
                } else {
                    let raw = f.get_name().to_string_lossy().into_owned();
                    Ok(Expr::Var(VarExpr {
                        name: self.param(&raw)?,
                        dtype: Ty::from(bve),
                    }))
                }
            }
            BasicValueEnum::PointerValue(p) => {
                if let Some(inst) = p.as_instruction() {
                    let n = self.name(inst)?;
                    if inst.get_opcode() == Op::Alloca {
                        // An alloca used as a value is the cell itself.
                        Ok(Expr::unary(UnOp::AddrOf, self.var(&n)))
                    } else {
                        Ok(Expr::Var(VarExpr {
                            name: n,
                            dtype: Ty::from(bve),
                        }))
                    }
                } else if p.is_null() {
                    Ok(Expr::Literal(super::Lit::NullPtr))
                } else {
                    let raw = p.get_name().to_string_lossy().into_owned();
                    Ok(Expr::Var(VarExpr {
                        name: self.param(&raw)?,
                        dtype: Ty::from(bve),
                    }))
                }
            }
            _ => Err("unsupported operand kind (struct/vector/array value)".to_string()),
        }
    }
}

fn build(f: &FunctionValue<'_>, reserved: &HashSet<String>) -> Result<Function, String> {
    let sig = sig_of(f);
    let mut vnames = Namer::new(reserved);

    // parameters
    let mut params = HashMap::new();
    let mut named_params = Vec::new();
    for (i, p) in f.get_params().iter().enumerate() {
        let raw = value_name(p);
        if raw.is_empty() {
            return Err(format!(
                "parameter {i} has no name; compile with -fno-discard-value-names \
                 (the lltp frontend does by default)"
            ));
        }
        let c = vnames.value(&raw);
        params.insert(raw, c.clone());
        named_params.push(Param {
            name: c,
            ty: Ty::from(*p),
        });
    }

    // block labels
    let blocks = f.get_basic_blocks();
    let mut labels = HashMap::new();
    for (i, bb) in blocks.iter().enumerate() {
        let raw = bb.get_name().to_string_lossy().into_owned();
        // a label and a value are the same identifier in the target
        // language, so the labels are taken from the namer that already holds the
        // reserved function names and the parameter names.
        labels.insert(*bb, block_label(&mut vnames, &raw, i));
    }
    // The function's entry is the first basic block LLVM emitted.
    let entry_label = labels[&blocks[0]].clone();

    // pass 1: name every value-producing instruction
    let mut names = HashMap::new();
    let mut locals = Vec::new();
    for bb in &blocks {
        for inst in bb.get_instructions() {
            if !defines_value(inst)? {
                continue;
            }
            let hint = inst
                .get_name()
                .map(|c| c.to_string_lossy().into_owned())
                .unwrap_or_default();
            let n = vnames.value(&hint);
            let ty = if inst.get_opcode() == Op::Alloca {
                alloca_ty(inst)?
            } else if inst.get_opcode() == Op::Phi {
                phi_ty(inst)?
            } else {
                result_ty(inst)?
            };
            locals.push((n.clone(), ty));
            names.insert(inst, n);
        }
    }

    let types: HashMap<String, Ty> = locals.iter().cloned().collect();

    let cx = Cx {
        names,
        params,
        labels,
        types,
    };

    // phi incoming values per block (needs `cx` to resolve operands)
    let mut phis: HashMap<BasicBlock<'_>, PhiIn<'_>> = HashMap::new();
    for bb in &blocks {
        for inst in bb.get_instructions() {
            if inst.get_opcode() != Op::Phi {
                continue;
            }
            let phi = PhiValue::try_from(inst).map_err(|_| "phi is not a PhiValue")?;
            let mut incoming = Vec::new();
            for i in 0..phi.count_incoming() {
                let (v, from) = phi
                    .get_incoming(i)
                    .ok_or("phi incoming index out of range")?;
                incoming.push((from, cx.val(Some(Operand::Value(v)))?));
            }
            phis.entry(*bb)
                .or_default()
                .push((cx.name(inst)?, phi_ty(inst)?, incoming));
        }
    }

    // pass 2: translate
    let mut out_blocks = Vec::new();
    let mut edge_blocks = Vec::new();
    for bb in &blocks {
        let mut stmts = Vec::new();
        let mut term = None;
        for inst in bb.get_instructions() {
            let opc = inst.get_opcode();
            let opnd = |i: u32| inst.get_operand(i);
            match opc {
                Op::Alloca | Op::GetElementPtr => {}
                Op::Load => {
                    let dest = cx.var(&cx.name(inst)?);
                    stmts.push(assign(dest, Expr::unary(UnOp::ValuAt, cx.place(opnd(0))?)));
                }
                Op::Store => {
                    let value = cx.val(opnd(0))?;
                    stmts.push(assign(Expr::unary(UnOp::AddrOf, cx.place(opnd(1))?), value));
                }
                Op::ICmp => {
                    let p = inst.get_icmp_predicate().ok_or("icmp without predicate")?;
                    stmts.push(assign(
                        cx.var(&cx.name(inst)?),
                        Expr::cmp(
                            Cmp::Int(IntCmp::from(p)),
                            cx.val(opnd(0))?,
                            cx.val(opnd(1))?,
                        ),
                    ));
                }
                Op::FCmp => {
                    let p = inst.get_fcmp_predicate().ok_or("fcmp without predicate")?;
                    stmts.push(assign(
                        cx.var(&cx.name(inst)?),
                        Expr::cmp(
                            Cmp::Float(FloatCmp::from(p)),
                            cx.val(opnd(0))?,
                            cx.val(opnd(1))?,
                        ),
                    ));
                }
                Op::Call => match call_kind(inst)? {
                    CallKind::Skip => {}
                    kind => {
                        let n = inst.get_num_operands();
                        let args = (0..n - 1)
                            .map(|i| cx.val(opnd(i)))
                            .collect::<Result<Vec<_>, _>>()?;
                        let call = Expr::Call(CallExpr {
                            name: callee_name(inst)?,
                            args,
                        });
                        match kind {
                            CallKind::Value => stmts.push(assign(cx.var(&cx.name(inst)?), call)),
                            _ => stmts.push(Stmt::Eval(call)),
                        }
                    }
                },
                Op::Phi => {}
                Op::Br => match inst.get_num_operands() {
                    1 => {
                        let target = opnd(0)
                            .and_then(|o| o.block())
                            .ok_or("expected a block operand")?;
                        let copies = edge_copies(&phis, *bb, target)?;
                        stmts.extend(parallel_copy(copies, &mut vnames, &mut locals));
                        term = Some(Stmt::Branch(BranchStmt {
                            cond: None,
                            then_block: cx.label(opnd(0))?,
                            else_block: None,
                        }));
                    }
                    // LLVM operand order for a conditional br: cond, false, true
                    3 => {
                        let cond = cx.val(opnd(0))?;
                        let mut resolved = Vec::with_capacity(2);
                        for idx in [2u32, 1u32] {
                            let target = opnd(idx)
                                .and_then(|o| o.block())
                                .ok_or("expected a block operand")?;
                            let label = cx.label(opnd(idx))?;
                            let copies = edge_copies(&phis, *bb, target)?;
                            let copy_stmts = parallel_copy(copies, &mut vnames, &mut locals);
                            if copy_stmts.is_empty() {
                                resolved.push(label);
                            } else {
                                // The split block's name comes from the same
                                // namespace as the labels it sits between.
                                let split = vnames.value(&format!("{}_to_{label}", cx.labels[bb]));
                                // The copies happen on the edge, so the split block
                                // falls through to its target.
                                edge_blocks.push(Block::build(
                                    split.clone(),
                                    copy_stmts,
                                    Some(Stmt::Branch(BranchStmt {
                                        cond: None,
                                        then_block: label,
                                        else_block: None,
                                    })),
                                ));
                                resolved.push(split);
                            }
                        }
                        let else_bb = resolved.pop().ok_or("conditional br lost its targets")?;
                        let then_bb = resolved.pop().ok_or("conditional br lost its targets")?;
                        term = Some(Stmt::Branch(BranchStmt {
                            cond: Some(cond),
                            then_block: then_bb,
                            else_block: Some(else_bb),
                        }));
                    }
                    n => return Err(format!("br with {n} operands")),
                },
                Op::Return => {
                    term = Some(if inst.get_num_operands() == 0 {
                        Stmt::Ret(RetStmt { value: None })
                    } else {
                        Stmt::Ret(RetStmt {
                            value: cx.val(opnd(0)).ok(),
                        })
                    });
                }
                Op::Unreachable => term = Some(Stmt::Unreachable),
                other => {
                    if let Some(kind) = CastKind::from_opcode(other) {
                        stmts.push(assign(
                            cx.var(&cx.name(inst)?),
                            Expr::Cast(CastExpr {
                                data: Box::new(cx.val(opnd(0))?),
                                dtype: result_ty(inst)?,
                                kind,
                            }),
                        ));
                    } else if let Some(op) = BinOp::from_opcode(other) {
                        stmts.push(assign(
                            cx.var(&cx.name(inst)?),
                            Expr::binary(op, cx.val(opnd(0))?, cx.val(opnd(1))?),
                        ));
                    } else {
                        return Err(format!("unsupported instruction `{other:?}`"));
                    }
                }
            }
        }
        let label = cx.labels[bb].clone();
        out_blocks.push(Block::build(label, stmts, term));
    }

    out_blocks.extend(edge_blocks);

    // `Cfg::assemble` is what derives `pred` and `exits`,
    // so the recovery does not link edges on its own.
    let cfg = Cfg::assemble(entry_label, out_blocks);

    Ok(Function {
        sig: FnSig {
            name: sig.name,
            params: named_params,
            ret: sig.ret,
            variadic: sig.variadic,
        },
        locals,
        cfg,
        body: Vec::new(),
    })
}
