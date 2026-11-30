//! The driver for the sample `Language` implementation.
//!
//! The backend itself lives in `src/backend/c_sample.rs`, which is also where its
//! goldens are: `tests/roundtrip.rs` runs it through the compile-and-run oracle, so the
//! sample has to be importable from a test crate, and an integration test cannot import
//! an example. This file is the seam a caller uses - a fixture, a backend, `pipeline()`.
//!
//! Run with: `cargo run --example pipeline [tests/fixtures/<name>.c]`

use std::path::PathBuf;
use std::process::ExitCode;

use lltp::backend::c_sample::CLanguage;
use lltp::frontend::{FrontendConfig, compile_c_to_ir};
use lltp::pipeline;

pub fn main() -> ExitCode {
    let src = PathBuf::from(
        std::env::args()
            .nth(1)
            .unwrap_or_else(|| "tests/fixtures/alpha_beta.c".to_string()),
    );
    let cfg = FrontendConfig::default();
    let ir = match compile_c_to_ir(&cfg, &src) {
        Ok(compiled) => compiled,
        Err(e) => {
            eprintln!("{e:?}");
            return ExitCode::FAILURE;
        }
    };
    match pipeline(&CLanguage::new(), &ir.ir) {
        Ok(code) => {
            print!("{}", code);
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e:?}");
            ExitCode::FAILURE
        }
    }
}
