pub mod c_goto;
/// The sample `Language` implementation: the reference for a backend that covers the
/// whole emitter surface.
pub mod c_sample;
mod expr;
mod stmt;

use std::fmt::{self, Write};

use crate::hir::{Function, Module, Ty};
use crate::{hir::LowerError, passes::Lowering};
use tracing::debug;

pub use expr::ExprEmitter;
pub use stmt::StmtEmitter;

/// The capability surface lowering passes consult. Kept object-safe so
/// `Box<dyn Lowering>` passes can read flags through `&dyn LowerTarget`;
/// `Language` itself carries generic emitter methods and is not object-safe.
pub trait LowerTarget {
    fn name(&self) -> &str;

    /// If false, the middle-end MUST rewrite all `Match` HIR nodes into
    /// if/else chains before reaching the backend.
    fn allows_match(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST rewrite all `Closure` HIR nodes into
    /// deferred records before reaching the backend.
    fn allows_closures(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST monomorphize generic HIR nodes before
    /// reaching the backend.
    fn allows_generics(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST erase async/await into an explicit state
    /// machine before reaching the backend.
    fn allows_async(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST map threads onto the target's threading
    /// primitives before reaching the backend.
    fn allows_threads(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST lower locks to a target-compatible
    /// primitive before reaching the backend.
    fn allows_locks(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST rewrite raw-pointer HIR nodes into the
    /// target's safe reference types, or gate them behind `unsafe`.
    fn allows_raw_pointers(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST rewrite all `Try`/`Catch` HIR nodes into
    /// error-code propagation before reaching the backend.
    fn allows_exceptions(&self) -> bool {
        false
    }
    /// The backend may assume it is only called for single-value returns when
    /// this is false.
    fn allows_multiple_return(&self) -> bool {
        false
    }
    /// If false, the backend may not manually handle errors, & must use
    /// try/catch statements for error handling
    fn allows_unwind_fork(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST flatten inheritance hierarchies into
    /// composition before reaching the backend.
    fn allows_inheritance(&self) -> bool {
        false
    }
    /// The backend may assume only required arguments are present when this is
    /// false.
    fn allows_default_args(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST lower unions to tagged buffers before
    /// reaching the backend.
    fn allows_union(&self) -> bool {
        false
    }
    /// Ignored by the backend; reserved for the frontend to signal whether
    /// macro-style codegen is permitted.
    fn allows_macros(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST rewrite all `Goto` HIR nodes into
    /// structured control flow before reaching the backend. A `Goto` that
    /// survives to emission is reported as `PipelineError::DisallowedStmtError`,
    /// so the emitter is never reached for it; `emit_goto` panics only when this
    /// flag is true without an override, which is a bug in the backend.
    fn allows_goto(&self) -> bool {
        false
    }
    /// If false, the middle-end MUST rewrite all `Switch` HIR nodes into
    /// if/else chains before reaching the backend. A `Switch` that survives to
    /// emission is reported as `PipelineError::DisallowedStmtError`, so the
    /// emitter is never reached for it; `emit_switch` panics only when this flag
    /// is true without an override, which is a bug in the backend.
    fn allows_switch(&self) -> bool {
        false
    }
}

pub trait Language: LowerTarget + ExprEmitter + StmtEmitter {
    /// Default: unsupported for this backend. Panics on reach (see
    /// `ExprEmitter`/`StmtEmitter` defaults).
    fn emit_function(&self, func: &Function, out: &mut impl Write) -> fmt::Result {
        let _ = (func, out);
        unreachable!(
            "`emit_function` has no override for this backend; set the matching `allows_*()` flag to false or implement the emitter"
        )
    }

    /// Default: unsupported for this backend. Panics on reach (see
    /// `ExprEmitter`/`StmtEmitter` defaults).
    fn emit_ty(&self, ty: &Ty, out: &mut impl Write) -> fmt::Result {
        let _ = (ty, out);
        unreachable!(
            "`emit_ty` has no override for this backend; set the matching `allows_*()` flag to false or implement the emitter"
        )
    }

    /// The whole translation unit: header, struct definitions, prototypes, functions.
    /// `pipeline()` runs the capability check over every function before this is called,
    /// because a struct definition is module-level and cannot be printed against a
    /// partial picture.
    ///
    /// Default: unsupported for this backend. Panics on reach (see
    /// `ExprEmitter`/`StmtEmitter` defaults).
    fn emit_module(&self, module: &Module, out: &mut impl Write) -> fmt::Result {
        let _ = (module, out);
        unreachable!(
            "`emit_module` has no override for this backend; set the matching `allows_*()` flag to false or implement the emitter"
        )
    }

    /// Lowering passes contributed by a backend, run by `lower` (the B-core).
    /// Structural passes are library-owned and flags-driven; semantic passes
    /// (memory mapping, error propagation) are authored per target.
    fn pipeline(&self) -> Vec<Box<dyn Lowering>> {
        Vec::<Box<dyn Lowering>>::new()
    }

    /// A-veneer entry point: runs `pipeline()` through the B-core. Backends
    /// that need bespoke lowering override this method (instead of or in
    /// addition to supplying `pipeline()`). `self` is a concrete backend, so
    /// it coerces to `&dyn LowerTarget` for the boxed passes.
    ///
    /// The capability check runs after every pass, so a pass may legitimately
    /// introduce a node the target disallows as long as a later pass in the same
    /// pipeline removes it; only what is still present when `lower` returns is
    /// reported as `PipelineError::DisallowedStmtError`.
    fn lower(&self, func: &mut Function) -> Result<(), LowerError>
    where
        Self: Sized,
    {
        for pass in &self.pipeline() {
            debug!(pass = pass.name(), func = %func.sig.name, "running lowering pass");
            pass.apply(func, self)?;
        }
        Ok(())
    }
}
