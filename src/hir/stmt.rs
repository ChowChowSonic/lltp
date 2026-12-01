use crate::hir::{Expr, Lit, Ty, expr::VarExpr};

impl BranchStmt {
    pub fn is_conditional(&self) -> bool {
        self.cond.is_some()
    }

    pub fn then_target(&self) -> &str {
        &self.then_block
    }

    pub fn else_target(&self) -> Option<&str> {
        self.else_block.as_deref()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BranchStmt {
    pub cond: Option<Expr>,
    pub then_block: String,
    pub else_block: Option<String>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct RetStmt {
    pub value: Option<Expr>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct IfStmt {
    pub cond: Expr,
    pub then_stmts: Vec<Stmt>,
    pub else_stmts: Vec<Stmt>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct SwitchStmt {
    pub value: Expr,
    pub cases: Vec<(Lit, Vec<Stmt>)>,
    pub default: Vec<Stmt>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct LetStmt {
    pub dest: Box<Expr>,
    pub src: Box<Expr>,
}
/// Where a loop's guard is evaluated, relative to its body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopKind {
    /// The guard runs before any body statement: `while (guard)`.
    PreTest,
    /// At least one body statement runs before the guard: `do { … } while (guard)`.
    PostTest,
    /// A pre-test guard plus an induction variable the loop steps by a constant:
    /// `for (init; guard; step)`.
    Counted,
    /// No guard: the loop is left only through `Break`.
    Unconditional,
}

/// The variable a counted loop steps. `init` is the value that reaches the guard on
/// the entry edge, `step` the update on the way back; either may be absent, since a
/// `for` with no init clause is still a counted loop.
#[derive(Debug, Clone, PartialEq)]
pub struct InductionVar {
    pub name: String,
    pub init: Option<Expr>,
    pub step: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LoopStmt {
    pub kind: LoopKind,
    /// The condition that must hold for the loop to run again. `None` when the loop
    /// node itself does not test: the test then stays inside the body.
    pub guard: Option<Expr>,
    /// The block the guard is read in.
    pub test_block: Option<String>,
    /// Whether this node reads the guard. When the test point is inside the body,
    /// the `If` stays there and the node carries no guard.
    pub guard_at_node: bool,
    /// The block control returns to when the guard holds.
    pub latch: Option<String>,
    /// The block the loop region is entered at, so a node can be read back against
    /// the graph it came from.
    pub header: Option<String>,
    /// The induction variable, when the shape claims a counted loop.
    pub induction: Option<InductionVar>,
    pub body: Vec<Stmt>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct GotoStmt {
    pub target: String,
}
#[derive(Debug, Clone, PartialEq)]
pub struct LabelStmt {
    pub name: String,
}
/// An `invoke`. Its arms are defined here rather than inherited from IR
/// operand order: `normal` is the control arm, `catches` are the exception arms
/// in the order recovery recorded them.
#[derive(Debug, Clone, PartialEq)]
pub struct InvokeStmt {
    pub callee: String,
    pub args: Vec<Expr>,
    pub normal: String,
    pub catches: Vec<String>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CatchClause {
    pub param: Option<VarExpr>,
    pub exception_ty: Option<Ty>,
    pub body: Vec<Stmt>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct TryCatchStmt {
    pub try_body: Vec<Stmt>,
    pub catches: Vec<CatchClause>,
    pub finally_body: Option<Vec<Stmt>>,
}
/// Pure HIR statement AST node.
#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    Branch(BranchStmt),
    Ret(RetStmt),
    /// Structured if/else, produced by recovery passes and structurization.
    If(IfStmt),
    /// Structured switch, produced by recovery; lowered to `If` chains when
    /// the target cannot express it (`Language::allows_switch`).
    Switch(SwitchStmt),
    /// Represents a new SSA binding. `dest` is a place: either a plain name or
    /// `AddrOf(name)` when the target is a memory cell.
    Let(LetStmt),
    /// Evaluate an expression for its effect only — a void call has no def.
    Eval(Expr),
    /// `unreachable`: a block that cannot be entered.
    Unreachable,
    /// Structured loop with an optional pre-condition (`while (cond)` or infinite `loop`).
    Loop(LoopStmt),
    Break,
    Continue,
    Goto(GotoStmt),
    Label(LabelStmt),
    TryCatch(TryCatchStmt),
    /// `invoke`: control flows to `normal`; `catches` are exception arms, kept
    /// out of the graph's control edges.
    Invoke(InvokeStmt),
}

impl Stmt {
    /// Helper to construct a `Stmt::Ret` with a value.
    pub fn ret(val: Expr) -> Self {
        Stmt::Ret(RetStmt { value: Some(val) })
    }

    /// Helper to construct a void `Stmt::Ret`.
    pub fn ret_void() -> Self {
        Stmt::Ret(RetStmt { value: None })
    }

    /// Helper to construct a `Stmt::If`.
    pub fn if_then_else(cond: Expr, then_stmts: Vec<Stmt>, else_stmts: Vec<Stmt>) -> Self {
        Stmt::If(IfStmt {
            cond,
            then_stmts,
            else_stmts,
        })
    }

    /// Helper to construct a `Stmt::Let` binding.
    pub fn let_binding(dest: Expr, src: Expr) -> Self {
        Stmt::Let(LetStmt {
            dest: Box::new(dest),
            src: Box::new(src),
        })
    }
}

/// The clauses of a counted loop, ready to print as `for (init; guard; step) body`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ForParts<'a> {
    pub name: &'a str,
    pub init: Option<&'a Expr>,
    pub guard: &'a Expr,
    /// The value the variable takes on each step, so the clause is `name = step`.
    pub step: &'a Expr,
    /// The loop body without its trailing step.
    pub body: &'a [Stmt],
}

impl LoopStmt {
    /// Split a counted loop into `for` clauses. The step stays at the end of `body` in
    /// the tree, so a `continue` still reaches it; a `for` runs it there on its own.
    /// `None` when the loop is not counted or the body does not end in the step, and
    /// the caller then prints it as a `while`.
    pub fn for_parts(&self) -> Option<ForParts<'_>> {
        if self.kind != LoopKind::Counted {
            return None;
        }
        let ind = self.induction.as_ref()?;
        let step = ind.step.as_ref()?;
        let guard = self.guard.as_ref()?;
        let end = self
            .body
            .iter()
            .rposition(|s| !matches!(s, Stmt::Branch(_)))?;
        match &self.body[end] {
            Stmt::Let(l)
                if matches!(l.dest.as_ref(), Expr::Var(v) if v.name == ind.name)
                    && l.src.as_ref() == step =>
            {
                Some(ForParts {
                    name: &ind.name,
                    init: ind.init.as_ref(),
                    guard,
                    step,
                    body: &self.body[..end],
                })
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::op::BinOp;

    const I32: Ty = Ty::Int(32, true);

    fn next() -> Expr {
        Expr::binary(BinOp::Add, Expr::var("i", I32), Expr::int(1, 32, true))
    }

    fn counted(body: Vec<Stmt>) -> LoopStmt {
        LoopStmt {
            kind: LoopKind::Counted,
            guard: Some(Expr::var("c", Ty::Bool)),
            test_block: None,
            guard_at_node: true,
            latch: None,
            header: None,
            induction: Some(InductionVar {
                name: "i".to_string(),
                init: Some(Expr::int(0, 32, true)),
                step: Some(next()),
            }),
            body,
        }
    }

    fn step_stmt() -> Stmt {
        Stmt::let_binding(Expr::var("i", I32), next())
    }

    fn work() -> Stmt {
        Stmt::let_binding(Expr::var("t", I32), Expr::int(7, 32, true))
    }

    #[test]
    fn a_counted_loop_splits_off_its_trailing_step() {
        let l = counted(vec![work(), step_stmt()]);
        let p = l.for_parts().expect("for clauses");
        assert_eq!(p.name, "i");
        assert_eq!(p.init, Some(&Expr::int(0, 32, true)));
        assert_eq!(p.step, &next());
        assert_eq!(p.body, &[work()]);
    }

    #[test]
    fn a_step_loop_with_nothing_else_has_an_empty_body() {
        let l = counted(vec![step_stmt()]);
        assert!(l.for_parts().expect("for clauses").body.is_empty());
    }

    #[test]
    fn a_body_that_does_not_end_in_the_step_stays_a_while() {
        let l = counted(vec![step_stmt(), work()]);
        assert!(l.for_parts().is_none());
    }

    #[test]
    fn a_loop_that_is_not_counted_stays_a_while() {
        let mut l = counted(vec![work(), step_stmt()]);
        l.kind = LoopKind::PreTest;
        assert!(l.for_parts().is_none());
    }
}
