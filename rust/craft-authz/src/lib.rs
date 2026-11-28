//! `craft-authz`: Zero-dependency, `#![forbid(unsafe_code)]` pure-Rust reference prototype of
//! transactional embedded ReBAC for FigCraft (`#742` / `#1866`).
//!
//! Includes:
//! - Declarative schema DSL (`access_schema!`) with `fk`, `inherit`, `roles`, `can`, `|`, `&`, `-`, `->`, `every(...)->`
//! - Exact formal semantics matching the 27 zero-`sorry` Lean 4 theorems of `dads-framework/formal/access-proofs`
//! - Recursive decision-tree explainer (`explain`) with `ALLOW` / `DENY` / `BLOCKED` and expired-grant witnesses
//! - ASCII hierarchy tree (`format_access_tree`) and SpiceDB `.zed` emitter (`emit_zed`)
//! - Zero-boilerplate policy testing harness (`testing::AccessHarness`, `assert_matrix!`, `AccessScenario`)

pub mod dsl;
pub mod emit;
pub mod engine;
pub mod explain;
pub mod figcraft;
pub mod model;
pub mod store;
pub mod testing;

pub use emit::{GENERATED_ZED_HEADER, emit_zed, format_access_tree};
pub use engine::Authorizer;
pub use explain::{PermissionExplanation, PermissionTrace, TraceOutcome};
pub use figcraft::try_figcraft_model;
pub use model::{
    AccessModel, Actor, ArrowTarget, ColumnRelation, CompileError, Expr, PermissionDef, RelTarget,
    RelationDef, Subject, Tuple, ValidationError,
};
pub use store::{AccessStore, InMemoryStore, Transaction, WriteOp};
pub use testing::{
    AccessFailure, AccessHarness, AccessScenario, ControllableClock, DurationParseError,
    MatrixDecision, ScenarioStep, parse_duration_secs, prove_scenario,
};
