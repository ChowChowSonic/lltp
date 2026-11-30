use crate::IrFormat;
use std::fmt;
use std::io::Error;
use std::path::PathBuf;
use thiserror::Error;

/// Top-level error for HIR operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirError {
    Lower(LowerError),
    Structurize(StructurizeError),
    Verify(VerifyError),
}

impl fmt::Display for HirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HirError::Lower(e) => write!(f, "lowering error: {e}"),
            HirError::Structurize(e) => write!(f, "structurize error: {e}"),
            HirError::Verify(e) => write!(f, "verify error: {e}"),
        }
    }
}

impl std::error::Error for HirError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            HirError::Lower(e) => Some(e),
            HirError::Structurize(e) => Some(e),
            HirError::Verify(e) => Some(e),
        }
    }
}

impl From<LowerError> for HirError {
    fn from(e: LowerError) -> Self {
        HirError::Lower(e)
    }
}

impl From<StructurizeError> for HirError {
    fn from(e: StructurizeError) -> Self {
        HirError::Structurize(e)
    }
}

impl From<VerifyError> for HirError {
    fn from(e: VerifyError) -> Self {
        HirError::Verify(e)
    }
}

/// Errors verifying a structured body against its control-flow shape.
#[derive(Error, Debug, Clone, PartialEq, Eq)]
pub enum VerifyError {
    #[error("break outside any loop")]
    BreakOutsideLoop,
    #[error("continue outside any loop")]
    ContinueOutsideLoop,
    #[error("goto to unknown label {0:?}")]
    UnknownLabel(String),
    #[error("structured input must not contain Branch")]
    BranchInStructuredInput,
}

/// Errors occurring during lowering from LLVM IR into HIR.
#[derive(Error, Debug, Clone, PartialEq, Eq)]
pub enum LowerError {
    #[error("malformed basic block: {0:?}")]
    MalformedBlock(String),
    #[error("block has no instructions: {0:?}")]
    MissingInstruction(String),
    #[error("{op:?}: missing operand at index {index:?}")]
    MissingOperand { op: &'static str, index: usize },
    #[error("unsupported instruction opcode: {0:?}")]
    UnsupportedOpcode(String),
    #[error("unsupported operand kind: {0:?}")]
    UnsupportedOperandKind(String),
    #[error("expected a value operand")]
    ExpectedValueOperand,
    #[error("function has no entry basic block")]
    NoFirstBlock,
    #[error("constant extraction failed: {0:?}")]
    ConstantExtractionFailed(&'static str),
    #[error("cannot recover `{func:?}`: {detail:?}")]
    RecoverError { func: String, detail: String },
    #[error("Unknown error encountered: {0}")]
    Other(String),
}

/// Errors occurring during control-flow structurization.
#[derive(Error, Debug, Clone, PartialEq, Eq)]
pub enum StructurizeError {
    #[error("irreducible control flow: every cycle has a single entry after node splitting")]
    IrreducibleControlFlow,
    #[error("multi-exit loop at header {header} with divergent exits {exits:?}")]
    MultiExitLoop { header: String, exits: Vec<String> },
    #[error("abnormal loop exit from {block:?} to {target:?}")]
    AbnormalLoopExit { block: String, target: String },
    #[error("continue from {block:?} returns to the header without passing the guard in {latch:?}")]
    ContinueSkipsGuard { block: String, latch: String },
    #[error("abnormal entry into loop {header:?} at {block:?} from {src:?}")]
    AbnormalLoopEntry {
        header: String,
        block: String,
        src: String,
    },
    #[error("Enested loop {header:?} jumps out of its parent to {exit:?}")]
    NestedLoopEscapedParent { header: String, exit: String },
    #[error("unsupported fan-out from block {block:?} to {successors:?}")]
    UnsupportedFanOut { block: String, successors: usize },
    /// The block whose fan-out arms re-converge at different joins.
    #[error("parallel acyclic joins after fork {fork:?} require node splitting")]
    ParallelJoinsNeedNodeSplitting { fork: String },
    #[error("unknown block in control flow graph: {0:?}")]
    UnknownBlock(String),
    #[error("block {block:?} has no branch condition for the edge to {target:?}")]
    BadBranchEdge { block: String, target: String },
    #[error("region from {entry:?} to {exit:?} is not an acyclic region with a single exit")]
    NotAcyclicRegion { entry: String, exit: String },
    #[error("switch arms empty for block {0:?}")]
    EmptySwitchArms(String),
}

#[derive(Error, Debug)]
pub enum IngestError {
    #[error("Cannot read {path:?}: {detail:?}")]
    Read { path: PathBuf, detail: String },
    #[error("cannot parse {origin:?} as {format:?}: {detail:?}")]
    Parse {
        origin: String,
        format: IrFormat,
        detail: String,
    },
}

#[derive(Error, Debug)]
pub enum FrontendError {
    /// The compiler executable could not be started.
    #[error(
        "could not run `{clang:?}` due to reason:\n({source:?}); is it installed? set LLTP_CLANG to override"
    )]
    Spawn { clang: String, source: Error },
    /// clang ran but exited non-zero (e.g. a C syntax error).
    #[error("clang failed:\n{stderr}")]
    Compile { stderr: String },
    #[error("clang produced non-UTF-8 output")]
    NotUtf8,
}

#[derive(Error, Debug)]
pub enum PipelineError {
    #[error("Unable to ingest IR due to reason:\n{0}")]
    IngestError(IngestError),
    #[error("Unable to ingest IR due to reason:\n{0}")]
    ModuleParsingError(LowerError),
    #[error("Failed to properly apply passes to IR due to reason:\n{0}")]
    PassApplicationError(String),
    #[error(
        "Refusing to convert IR into the {0} language - IR contains disallowed instructions. Please write a pass to remove all {1} statements"
    )]
    DisallowedStmtError(String, String),
    #[error("Failed to emit function {0} due to reason:\n{1}")]
    FunctionEmissionError(String, String),
    /// A backend that prints a whole translation unit (header, struct definitions,
    /// prototypes) fails at module level, not per function.
    #[error("Failed to emit the module due to reason:\n{0}")]
    ModuleEmissionError(String),
}
