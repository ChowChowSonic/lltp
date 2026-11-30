//! The `Language` trait's policies, tested against backends that implement neither
//! emitter surface.
//!
//! The sample implementation itself is `src/backend/c_sample.rs`, where its goldens
//! live: an integration test cannot import an example, so the backend has to be in the
//! library for `tests/roundtrip.rs` to run it through the compile-and-run oracle as
//! well as the goldens here.

use lltp::backend::{ExprEmitter, Language, LowerTarget, StmtEmitter};
use lltp::errors::{LowerError, PipelineError};
use lltp::hir::stmt::SwitchStmt;
use lltp::hir::{Expr, Function, Lit, Stmt, Ty};
use lltp::passes::Lowering;
use lltp::pipeline;

const I32: Ty = Ty::Int(32, true);

#[test]
fn backend_name() {
    assert_eq!(lltp::backend::c_sample::CLanguage::new().name(), "C");
}

/// A capability claimed without an override is a bug in the backend, so the default
/// emitter exposes it immediately rather than handing back a value a caller could
/// ignore.
#[test]
#[should_panic = "has no override for this backend"]
fn claimed_capability_without_an_override_panics() {
    struct ClaimsSwitch;

    impl LowerTarget for ClaimsSwitch {
        fn name(&self) -> &str {
            "claims-switch"
        }
        fn allows_switch(&self) -> bool {
            true
        }
    }
    impl ExprEmitter for ClaimsSwitch {}
    impl StmtEmitter for ClaimsSwitch {}
    impl Language for ClaimsSwitch {}

    let stmt = Stmt::Switch(SwitchStmt {
        value: Expr::var("x", I32),
        cases: vec![(
            Lit::Int {
                value: 1,
                bits: 32,
                signed: true,
            },
            vec![Stmt::ret(Expr::int(0, 32, true))],
        )],
        default: Vec::new(),
    });
    let mut out = String::new();
    // The default `emit_switch` panics before any value can be returned.
    ClaimsSwitch
        .emit_stmt(&stmt, &mut out)
        .expect("unreachable: the default panics");
}

/// The other arm of the same policy: a pass may legitimately introduce a node the
/// target cannot represent as long as a later pass removes it. What is still present
/// when the pipeline reaches emission is reported as an error, so the caller is
/// expected to add the removing pass rather than take a panic.
#[test]
fn a_disallowed_node_left_by_the_passes_is_reported_not_panicked() {
    struct AddsSwitch;

    impl Lowering for AddsSwitch {
        fn name(&self) -> &'static str {
            "adds-switch"
        }
        fn apply(&self, func: &mut Function, _target: &dyn LowerTarget) -> Result<(), LowerError> {
            func.body.push(Stmt::Switch(SwitchStmt {
                value: Expr::var("x", I32),
                cases: Vec::new(),
                default: Vec::new(),
            }));
            Ok(())
        }
    }

    struct DisallowsSwitch;

    impl ExprEmitter for DisallowsSwitch {}
    impl StmtEmitter for DisallowsSwitch {}

    impl LowerTarget for DisallowsSwitch {
        fn name(&self) -> &str {
            "disallows-switch"
        }
        // `allows_switch()` is false, and the pipeline above has no pass that
        // removes what it adds.
    }
    impl Language for DisallowsSwitch {
        fn pipeline(&self) -> Vec<Box<dyn Lowering>> {
            vec![Box::new(AddsSwitch)]
        }
    }

    let ir = "define i32 @f() {\nentry:\n  ret i32 0\n}\n";
    match pipeline(&DisallowsSwitch, ir) {
        Err(PipelineError::DisallowedStmtError(lang, node)) => {
            assert_eq!(lang, "disallows-switch");
            assert_eq!(node, "Switch");
        }
        other => panic!("expected a disallowed-statement error, got {other:?}"),
    }
}
