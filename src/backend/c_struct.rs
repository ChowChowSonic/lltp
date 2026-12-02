//! Structured C emitter: prints the tree `Function::structurize` builds, using `for`
//! for counted loops. Types and expressions print the way the goto baseline does.

use std::fmt::Write;

use super::c_goto::{decl, lvalue, prelude, proto, val};
use crate::hir::stmt::{IfStmt, LetStmt, LoopKind, LoopStmt, RetStmt};
use crate::hir::structurize::is_placeholder;
use crate::hir::{Expr, Function, Module, Stmt};

/// Emit a whole module as one C translation unit. Every function must have been
/// structurized first, since only its tree is printed.
pub fn emit_module(m: &Module) -> Result<String, String> {
    let mut o = prelude(m, "structured")?;
    for f in &m.funcs {
        emit_function(f, &mut o).map_err(|e| format!("in `{}`: {e}", f.sig.name))?;
        o.push('\n');
    }
    Ok(o)
}

fn emit_function(f: &Function, o: &mut String) -> Result<(), String> {
    if f.body.is_empty() {
        return Err("the function has no structured body; structurize it first".to_string());
    }
    writeln!(o, "{} {{", proto(&f.sig, true)?).expect("write to String");
    for (name, ty) in &f.locals {
        writeln!(o, "    {};", decl(ty, name)?).expect("write to String");
    }
    block(&f.body, 1, o)?;
    writeln!(o, "}}").expect("write to String");
    Ok(())
}

fn block(stmts: &[Stmt], depth: usize, o: &mut String) -> Result<(), String> {
    for s in stmts {
        stmt(s, depth, o)?;
    }
    Ok(())
}

fn line(o: &mut String, depth: usize, text: &str) {
    writeln!(o, "{}{text}", "    ".repeat(depth)).expect("write to String");
}

fn stmt(s: &Stmt, depth: usize, o: &mut String) -> Result<(), String> {
    // It only keeps an otherwise empty block non-empty in the tree; C allows `{}`.
    if is_placeholder(s) {
        return Ok(());
    }
    match s {
        Stmt::Let(LetStmt { dest, src }) => {
            line(o, depth, &format!("{} = {};", lvalue(dest)?, val(src)?));
        }
        Stmt::Eval(e) => line(o, depth, &format!("{};", val(e)?)),
        Stmt::Ret(RetStmt { value: Some(v) }) => line(o, depth, &format!("return {};", val(v)?)),
        Stmt::Ret(RetStmt { value: None }) => line(o, depth, "return;"),
        Stmt::Break => line(o, depth, "break;"),
        Stmt::Continue => line(o, depth, "continue;"),
        Stmt::Unreachable => line(o, depth, "__builtin_unreachable();"),
        // The tree's own nesting replaces the CFG branch a block ended with.
        Stmt::Branch(_) => {}
        Stmt::If(i) => if_stmt(i, depth, o)?,
        Stmt::Loop(l) => loop_stmt(l, depth, o)?,
        other => return Err(format!("cannot emit {other:?} in the structured C emitter")),
    }
    Ok(())
}

fn if_stmt(i: &IfStmt, depth: usize, o: &mut String) -> Result<(), String> {
    line(o, depth, &format!("if ({}) {{", val(&i.cond)?));
    block(&i.then_stmts, depth + 1, o)?;
    if !i.else_stmts.is_empty() {
        line(o, depth, "} else {");
        block(&i.else_stmts, depth + 1, o)?;
    }
    line(o, depth, "}");
    Ok(())
}

fn loop_stmt(l: &LoopStmt, depth: usize, o: &mut String) -> Result<(), String> {
    // A counted loop's step stays last in the body, and a `for` runs it on `continue`.
    if let Some(f) = l.for_parts() {
        let init = match f.init {
            Some(i) => format!("{} = {}", f.name, val(i)?),
            None => String::new(),
        };
        line(
            o,
            depth,
            &format!(
                "for ({init}; {}; {} = {}) {{",
                val(f.guard)?,
                f.name,
                val(f.step)?
            ),
        );
        block(f.body, depth + 1, o)?;
        line(o, depth, "}");
        return Ok(());
    }
    let guard = match &l.guard {
        Some(Expr::Nop) | None => None,
        Some(g) => Some(val(g)?),
    };
    match guard {
        // The body's own `If` is the test, or the loop has none.
        None => {
            line(o, depth, "while (1) {");
            block(&l.body, depth + 1, o)?;
            line(o, depth, "}");
        }
        Some(g) if l.kind == LoopKind::PostTest => {
            line(o, depth, "do {");
            block(&l.body, depth + 1, o)?;
            line(o, depth, &format!("}} while ({g});"));
        }
        Some(g) => {
            line(o, depth, &format!("while ({g}) {{"));
            block(&l.body, depth + 1, o)?;
            line(o, depth, "}");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::cfg::Block;
    use crate::hir::op::BinOp;
    use crate::hir::stmt::InductionVar;
    use crate::hir::{Cfg, Ty};

    const I32: Ty = Ty::Int(32, true);

    fn next() -> Expr {
        Expr::binary(BinOp::Add, Expr::var("i", I32), Expr::int(1, 32, true))
    }

    fn work() -> Stmt {
        Stmt::let_binding(Expr::var("t", I32), Expr::int(7, 32, true))
    }

    fn step() -> Stmt {
        Stmt::let_binding(Expr::var("i", I32), next())
    }

    fn node(kind: LoopKind, guard: Option<Expr>, body: Vec<Stmt>) -> LoopStmt {
        let counted = kind == LoopKind::Counted;
        LoopStmt {
            kind,
            guard,
            test_block: None,
            guard_at_node: true,
            latch: None,
            header: None,
            induction: counted.then(|| InductionVar {
                name: "i".to_string(),
                init: Some(Expr::int(0, 32, true)),
                step: Some(next()),
            }),
            body,
        }
    }

    fn print(l: &LoopStmt) -> String {
        let mut o = String::new();
        loop_stmt(l, 0, &mut o).unwrap();
        o
    }

    fn flag() -> Option<Expr> {
        Some(Expr::var("c", Ty::Bool))
    }

    #[test]
    fn a_counted_loop_prints_as_a_for_without_its_step_in_the_body() {
        let out = print(&node(LoopKind::Counted, flag(), vec![work(), step()]));
        assert!(out.starts_with("for (i = "), "{out}");
        assert!(!out.contains("while"), "{out}");
        // Once in the header, not again in the body.
        assert_eq!(out.matches("i = ").count(), 2, "{out}");
    }

    #[test]
    fn a_pre_test_loop_prints_as_a_while() {
        let out = print(&node(LoopKind::PreTest, flag(), vec![work()]));
        assert!(out.starts_with("while (c) {"), "{out}");
    }

    #[test]
    fn a_post_test_loop_prints_as_a_do_while() {
        let out = print(&node(LoopKind::PostTest, flag(), vec![work()]));
        assert!(out.starts_with("do {"), "{out}");
        assert!(out.trim_end().ends_with("} while (c);"), "{out}");
    }

    #[test]
    fn a_loop_with_no_guard_runs_until_a_break() {
        let out = print(&node(LoopKind::Unconditional, None, vec![Stmt::Break]));
        assert!(out.starts_with("while (1) {"), "{out}");
        assert!(out.contains("break;"), "{out}");
    }

    #[test]
    fn a_counted_loop_that_does_not_end_in_its_step_prints_as_a_while() {
        let out = print(&node(LoopKind::Counted, flag(), vec![step(), work()]));
        assert!(out.starts_with("while (c) {"), "{out}");
    }

    #[test]
    fn the_structurizers_placeholder_prints_as_nothing() {
        let out = print(&node(
            LoopKind::PreTest,
            flag(),
            vec![Stmt::let_binding(
                Expr::var("_unused", Ty::Void),
                Expr::int(0, 32, true),
            )],
        ));
        assert!(!out.contains("_unused"), "{out}");
    }

    #[test]
    fn a_function_that_was_not_structurized_is_rejected() {
        let cfg = Cfg::assemble(
            "entry",
            vec![Block::build("entry", vec![], Some(Stmt::ret_void()))],
        );
        let f = Function::new("f", vec![], Ty::Void, cfg);
        assert!(emit_function(&f, &mut String::new()).is_err());
    }
}
