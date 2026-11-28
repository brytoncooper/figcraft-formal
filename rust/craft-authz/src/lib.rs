//! Zero-dependency, pure-Rust embedded ReBAC prototype (`craft-authz`).
//!
//! Implements the exact semantics proved by the 27 zero-`sorry` Lean 4 theorems in
//! `dads-framework/formal/access-proofs` (`DadsAccess.Model` and `DadsAccess.Semantics`):
//!
//! - Fail-closed unknown permissions.
//! - Revocation monotonicity and single-transaction tuple/FK updates.
//! - Exact expiration cutoffs (`expires_at <= now` is strictly inactive).
//! - Explicit `.unless(...)` exclusion (ban) dominance.
//! - Least-fixed-point cycle safety for recursive folders and mutually nested groups.
//! - Non-vacuous universal checks (`ThroughAll` fails closed on zero edges).
//! - Strict namespace isolation.
//! - Direct foreign-key `ColumnRelation` bindings without duplicating FKs into tuples.

#![forbid(unsafe_code)]

pub mod engine;
pub mod figcraft;
pub mod model;
pub mod store;

pub use engine::{Authorizer, Decision, ExplainStep};
pub use model::{
    AccessModel, Actor, ArrowTarget, ColumnRelation, Expr, PermissionDef, RelTarget, RelationDef,
    Subject, Tuple, ValidationError,
};
pub use store::{InMemoryStore, Transaction};
