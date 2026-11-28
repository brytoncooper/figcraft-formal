//! Policy testing harness (`AccessHarness`), controllable virtual clock, matrix diff tables,
//! and composable backend-agnostic scenarios (`AccessScenario` + `prove_scenario`).
//!
//! All library methods return typed `Result<_, AccessFailure>` with full decision-tree explanations
//! (zero `panic!`/`unwrap`/`expect` in library code). Use the `assert_can!`, `assert_cannot!`,
//! `assert_visible!`, `assert_matrix!`, and `assert_scenario!` macros in tests for concise failures.

use std::collections::HashSet;
use std::fmt;

use crate::engine::Authorizer;
use crate::model::{AccessModel, Actor, Subject, Tuple, ValidationError};
use crate::store::{AccessStore, InMemoryStore, Transaction};

/// Error returned when a human duration string cannot be parsed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DurationParseError(pub String);

impl fmt::Display for DurationParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid duration \"{}\"", self.0)
    }
}

impl std::error::Error for DurationParseError {}

/// Parse concise duration strings such as `"30s"`, `"15m"`, `"1h"`, `"2h30m"`, `"7d"` into seconds.
pub fn parse_duration_secs(input: &str) -> Result<u64, DurationParseError> {
    let s = input.trim();
    if s.is_empty() {
        return Err(DurationParseError(input.to_string()));
    }
    let mut total: u64 = 0;
    let mut num_buf = String::new();
    for c in s.chars() {
        if c.is_ascii_digit() {
            num_buf.push(c);
            continue;
        }
        if num_buf.is_empty() {
            return Err(DurationParseError(input.to_string()));
        }
        let val: u64 = num_buf
            .parse()
            .map_err(|_| DurationParseError(input.to_string()))?;
        num_buf.clear();
        let mult: u64 = match c {
            's' => 1,
            'm' => 60,
            'h' => 3_600,
            'd' => 86_400,
            _ => return Err(DurationParseError(input.to_string())),
        };
        total = total
            .checked_add(
                val.checked_mul(mult)
                    .ok_or_else(|| DurationParseError(input.to_string()))?,
            )
            .ok_or_else(|| DurationParseError(input.to_string()))?;
    }
    if !num_buf.is_empty() {
        return Err(DurationParseError(input.to_string()));
    }
    Ok(total)
}

/// Deterministic virtual clock (in seconds) for testing expiring grants and cutoffs.
#[derive(Clone, Debug)]
pub struct ControllableClock {
    now_secs: u64,
}

impl ControllableClock {
    pub fn new(start_secs: u64) -> Self {
        Self {
            now_secs: start_secs,
        }
    }

    pub fn now(&self) -> u64 {
        self.now_secs
    }

    pub fn advance_secs(&mut self, delta: u64) {
        self.now_secs = self.now_secs.saturating_add(delta);
    }

    pub fn advance(&mut self, duration: &str) -> Result<(), DurationParseError> {
        let secs = parse_duration_secs(duration)?;
        self.advance_secs(secs);
        Ok(())
    }
}

impl Default for ControllableClock {
    fn default() -> Self {
        Self::new(1_700_000_000)
    }
}

/// Expected decision in a permission matrix cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatrixDecision {
    Allow,
    Deny,
}

impl MatrixDecision {
    pub fn as_bool(self) -> bool {
        matches!(self, Self::Allow)
    }

    pub fn from_bool(allowed: bool) -> Self {
        if allowed { Self::Allow } else { Self::Deny }
    }
}

impl fmt::Display for MatrixDecision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allow => f.write_str("allow"),
            Self::Deny => f.write_str("deny"),
        }
    }
}

/// Rich diagnostic failure returned by [`AccessHarness`] assertions and [`prove_scenario`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccessFailure {
    pub message: String,
}

impl AccessFailure {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

impl fmt::Display for AccessFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for AccessFailure {}

impl From<ValidationError> for AccessFailure {
    fn from(err: ValidationError) -> Self {
        Self::new(err.to_string())
    }
}

impl From<DurationParseError> for AccessFailure {
    fn from(err: DurationParseError) -> Self {
        Self::new(err.to_string())
    }
}

/// Fluent builder returned by [`AccessHarness::grant`].
pub struct GrantBuilder<'h, 'm, S: AccessStore> {
    harness: &'h mut AccessHarness<'m, S>,
    resource_kind: String,
    resource_id: String,
    relation: String,
    expires_at: Option<u64>,
}

impl<S: AccessStore> GrantBuilder<'_, '_, S> {
    /// Set an expiration offset relative to the harness's virtual clock (e.g. `"1h"`, `"30m"`).
    pub fn expiring_in(mut self, duration: &str) -> Result<Self, AccessFailure> {
        let secs = parse_duration_secs(duration)?;
        self.expires_at = Some(self.harness.clock.now().saturating_add(secs));
        Ok(self)
    }

    /// Set an absolute expiration timestamp.
    pub fn expiring_at(mut self, timestamp: u64) -> Self {
        self.expires_at = Some(timestamp);
        self
    }

    pub fn to_subject(self, subject: Subject) -> Result<(), AccessFailure> {
        let mut tuple = Tuple::new(
            self.harness.namespace.clone(),
            self.resource_kind,
            self.resource_id,
            self.relation,
            subject,
        );
        tuple.expires_at = self.expires_at;
        let mut tx = Transaction::new();
        tx.grant(tuple);
        self.harness.store.commit(self.harness.model, tx)?;
        Ok(())
    }

    pub fn to_actor(self, actor: &Actor) -> Result<(), AccessFailure> {
        self.to_subject(Subject::direct(&actor.kind, &actor.id))
    }

    pub fn to_user(self, user_id: &str) -> Result<(), AccessFailure> {
        self.to_subject(Subject::direct("user", user_id))
    }

    pub fn to_entity(self, kind: &str, id: &str) -> Result<(), AccessFailure> {
        self.to_subject(Subject::direct(kind, id))
    }

    pub fn to_members(self, kind: &str, id: &str, relation: &str) -> Result<(), AccessFailure> {
        self.to_subject(Subject::subject_set(kind, id, relation))
    }

    pub fn to_anyone(self, kind: &str) -> Result<(), AccessFailure> {
        self.to_subject(Subject::wildcard(kind))
    }
}

/// Fluent builder returned by [`AccessHarness::revoke`].
pub struct RevokeBuilder<'h, 'm, S: AccessStore> {
    harness: &'h mut AccessHarness<'m, S>,
    resource_kind: String,
    resource_id: String,
    relation: String,
}

impl<S: AccessStore> RevokeBuilder<'_, '_, S> {
    pub fn from_subject(self, subject: Subject) -> Result<(), AccessFailure> {
        let mut tx = Transaction::new();
        tx.revoke(
            self.harness.namespace.clone(),
            self.resource_kind,
            self.resource_id,
            self.relation,
            subject,
        );
        self.harness.store.commit(self.harness.model, tx)?;
        Ok(())
    }

    pub fn from_actor(self, actor: &Actor) -> Result<(), AccessFailure> {
        self.from_subject(Subject::direct(&actor.kind, &actor.id))
    }

    pub fn from_user(self, user_id: &str) -> Result<(), AccessFailure> {
        self.from_subject(Subject::direct("user", user_id))
    }
}

/// Zero-boilerplate policy test harness mirroring `@dads-framework/access/testing`.
pub struct AccessHarness<'m, S: AccessStore = InMemoryStore> {
    model: &'m AccessModel,
    store: S,
    namespace: String,
    clock: ControllableClock,
}

impl<'m> AccessHarness<'m, InMemoryStore> {
    pub fn new(model: &'m AccessModel) -> Self {
        Self::with_store(model, InMemoryStore::new())
    }
}

impl<'m, S: AccessStore> AccessHarness<'m, S> {
    pub fn with_store(model: &'m AccessModel, store: S) -> Self {
        Self {
            model,
            store,
            namespace: "default".to_string(),
            clock: ControllableClock::default(),
        }
    }

    pub fn with_namespace(mut self, namespace: impl Into<String>) -> Self {
        self.namespace = namespace.into();
        self
    }

    pub fn with_clock(mut self, clock: ControllableClock) -> Self {
        self.clock = clock;
        self
    }

    pub fn now(&self) -> u64 {
        self.clock.now()
    }

    pub fn advance_time(&mut self, duration: &str) -> Result<(), AccessFailure> {
        self.clock.advance(duration)?;
        Ok(())
    }

    pub fn authorizer(&self) -> Authorizer<'_, S> {
        Authorizer::new(self.model, &self.store)
    }

    pub fn store(&self) -> &S {
        &self.store
    }

    pub fn grant(
        &mut self,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
    ) -> GrantBuilder<'_, 'm, S> {
        GrantBuilder {
            harness: self,
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
            expires_at: None,
        }
    }

    pub fn revoke(
        &mut self,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
    ) -> RevokeBuilder<'_, 'm, S> {
        RevokeBuilder {
            harness: self,
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
        }
    }

    pub fn set_fk(
        &mut self,
        entity: impl Into<String>,
        id: impl Into<String>,
        relation: impl Into<String>,
        target_entity: impl Into<String>,
        target_id: Option<&str>,
    ) -> Result<(), AccessFailure> {
        let mut tx = Transaction::new();
        tx.set_fk(
            self.namespace.clone(),
            entity,
            id,
            relation,
            target_entity,
            target_id.map(ToOwned::to_owned),
        );
        self.store.commit(self.model, tx)?;
        Ok(())
    }

    pub fn check_can(
        &self,
        actor: &Actor,
        resource_kind: &str,
        resource_id: &str,
        permission: &str,
    ) -> Result<(), AccessFailure> {
        let auth = self.authorizer();
        if auth.check(
            &self.namespace,
            actor,
            resource_kind,
            resource_id,
            permission,
            self.now(),
        ) {
            return Ok(());
        }
        let exp = auth.explain(
            &self.namespace,
            actor,
            resource_kind,
            resource_id,
            permission,
            self.now(),
        );
        Err(AccessFailure::new(format!(
            "Expected {actor} to HAVE {resource_kind}:{resource_id}#{permission}, but it was DENIED.\n\n{exp}"
        )))
    }

    pub fn check_cannot(
        &self,
        actor: &Actor,
        resource_kind: &str,
        resource_id: &str,
        permission: &str,
    ) -> Result<(), AccessFailure> {
        let auth = self.authorizer();
        if !auth.check(
            &self.namespace,
            actor,
            resource_kind,
            resource_id,
            permission,
            self.now(),
        ) {
            return Ok(());
        }
        let exp = auth.explain(
            &self.namespace,
            actor,
            resource_kind,
            resource_id,
            permission,
            self.now(),
        );
        Err(AccessFailure::new(format!(
            "Expected {actor} to NOT have {resource_kind}:{resource_id}#{permission}, but it was ALLOWED.\n\n{exp}"
        )))
    }

    pub fn check_visible(
        &self,
        actor: &Actor,
        resource_kind: &str,
        permission: &str,
        expected_ids: &[&str],
    ) -> Result<(), AccessFailure> {
        let auth = self.authorizer();
        let mut candidates = self
            .store
            .known_resource_ids(&self.namespace, resource_kind);
        for &eid in expected_ids {
            if !candidates.iter().any(|c| c == eid) {
                candidates.push(eid.to_string());
            }
        }
        candidates.sort();
        let actual = auth.lookup_resources(
            &self.namespace,
            actor,
            resource_kind,
            permission,
            &candidates,
            self.now(),
        );
        let mut expected_sorted: Vec<String> = expected_ids.iter().map(|s| (*s).into()).collect();
        expected_sorted.sort();
        if actual == expected_sorted {
            return Ok(());
        }
        Err(AccessFailure::new(self.format_visible_mismatch(
            actor,
            resource_kind,
            permission,
            &expected_sorted,
            &actual,
        )))
    }

    pub fn check_matrix(
        &self,
        resource_kind: &str,
        resource_id: &str,
        permissions: &[&str],
        cases: &[(&Actor, &[MatrixDecision])],
    ) -> Result<(), AccessFailure> {
        let auth = self.authorizer();
        let mut actual_grid = Vec::with_capacity(cases.len());
        let mut mismatches = Vec::new();
        for &(actor, expected_row) in cases {
            if expected_row.len() != permissions.len() {
                return Err(AccessFailure::new(format!(
                    "Matrix row for {actor} has {} decisions, expected {}.",
                    expected_row.len(),
                    permissions.len()
                )));
            }
            let mut row = Vec::with_capacity(permissions.len());
            for (&perm, &expected) in permissions.iter().zip(expected_row.iter()) {
                let actual = MatrixDecision::from_bool(auth.check(
                    &self.namespace,
                    actor,
                    resource_kind,
                    resource_id,
                    perm,
                    self.now(),
                ));
                row.push(actual);
                if actual != expected {
                    let exp = auth.explain(
                        &self.namespace,
                        actor,
                        resource_kind,
                        resource_id,
                        perm,
                        self.now(),
                    );
                    mismatches.push((actor, perm, expected, actual, exp.format_text()));
                }
            }
            actual_grid.push(row);
        }
        if mismatches.is_empty() {
            return Ok(());
        }
        Err(AccessFailure::new(format_matrix_failure(
            resource_kind,
            resource_id,
            permissions,
            cases,
            &actual_grid,
            &mismatches,
        )))
    }
    fn format_visible_mismatch(
        &self,
        actor: &Actor,
        resource_kind: &str,
        permission: &str,
        expected: &[String],
        actual: &[String],
    ) -> String {
        let auth = self.authorizer();
        let expected_set: HashSet<&str> = expected.iter().map(String::as_str).collect();
        let actual_set: HashSet<&str> = actual.iter().map(String::as_str).collect();
        let unexpected: Vec<&str> = actual
            .iter()
            .map(String::as_str)
            .filter(|id| !expected_set.contains(id))
            .collect();
        let missing: Vec<&str> = expected
            .iter()
            .map(String::as_str)
            .filter(|id| !actual_set.contains(id))
            .collect();
        let mut lines = vec![
            format!("Visible resources mismatch for {actor} on {resource_kind}#{permission}:"),
            format!("  expected: [{}]", expected.join(", ")),
            format!("  actual:   [{}]", actual.join(", ")),
        ];
        if !unexpected.is_empty() {
            lines.push(format!(
                "  unexpectedly visible: [{}]",
                unexpected.join(", ")
            ));
            for rid in unexpected.iter().take(3) {
                lines.push(
                    auth.explain(
                        &self.namespace,
                        actor,
                        resource_kind,
                        rid,
                        permission,
                        self.now(),
                    )
                    .format_text(),
                );
            }
        }
        if !missing.is_empty() {
            lines.push(format!("  missing:              [{}]", missing.join(", ")));
            for rid in missing.iter().take(3) {
                lines.push(
                    auth.explain(
                        &self.namespace,
                        actor,
                        resource_kind,
                        rid,
                        permission,
                        self.now(),
                    )
                    .format_text(),
                );
            }
        }
        lines.join("\n")
    }
}

fn format_matrix_failure(
    resource_kind: &str,
    resource_id: &str,
    permissions: &[&str],
    cases: &[(&Actor, &[MatrixDecision])],
    actual_grid: &[Vec<MatrixDecision>],
    mismatches: &[(&Actor, &str, MatrixDecision, MatrixDecision, String)],
) -> String {
    let actor_labels: Vec<String> = cases.iter().map(|(a, _)| a.to_string()).collect();
    let actor_w = actor_labels
        .iter()
        .map(String::len)
        .max()
        .unwrap_or(5)
        .max("actor".len());
    let perm_ws: Vec<usize> = permissions
        .iter()
        .map(|p| p.len().max("allow (got deny)".len()))
        .collect();

    let mut header_cells = vec![format!("{:<actor_w$}", "actor")];
    for (p, &w) in permissions.iter().zip(&perm_ws) {
        header_cells.push(format!("{p:<w$}"));
    }
    let sep = header_cells
        .iter()
        .map(|c| "-".repeat(c.len()))
        .collect::<Vec<_>>()
        .join("-+-");

    let mut table = vec![header_cells.join(" | "), sep];
    for ((label, (_, expected_row)), actual_row) in actor_labels
        .iter()
        .zip(cases.iter())
        .zip(actual_grid.iter())
    {
        let mut cells = vec![format!("{label:<actor_w$}")];
        for ((&exp, &act), &w) in expected_row
            .iter()
            .zip(actual_row.iter())
            .zip(perm_ws.iter())
        {
            let text = if exp == act {
                act.to_string()
            } else {
                format!("{exp} (got {act})")
            };
            cells.push(format!("{text:<w$}"));
        }
        table.push(cells.join(" | "));
    }

    let plural = if mismatches.len() == 1 { "" } else { "es" };
    let mut lines = vec![
        format!(
            "Permission matrix failed for {resource_kind}:{resource_id} ({} mismatch{plural}):",
            mismatches.len()
        ),
        String::new(),
        table.join("\n"),
        String::new(),
    ];
    for (actor, perm, expected, actual, exp) in mismatches {
        lines.push(format!(
            "- {actor} on {perm}: expected {expected}, got {actual}\n{exp}"
        ));
    }
    lines.join("\n")
}

/// One step in a reusable, backend-agnostic [`AccessScenario`].
#[derive(Clone, Debug)]
pub enum ScenarioStep {
    Grant {
        resource_kind: String,
        resource_id: String,
        relation: String,
        subject: Subject,
        expires_in: Option<String>,
    },
    Revoke {
        resource_kind: String,
        resource_id: String,
        relation: String,
        subject: Subject,
    },
    SetFk {
        entity: String,
        id: String,
        relation: String,
        target_entity: String,
        target_id: Option<String>,
    },
    AdvanceTime(String),
    ExpectCan {
        actor: Actor,
        resource_kind: String,
        resource_id: String,
        permission: String,
    },
    ExpectCannot {
        actor: Actor,
        resource_kind: String,
        resource_id: String,
        permission: String,
    },
    ExpectVisible {
        actor: Actor,
        resource_kind: String,
        permission: String,
        expected_ids: Vec<String>,
    },
}

/// Reusable, composable authorization scenario that runs identically against any [`AccessStore`].
#[derive(Clone, Debug)]
pub struct AccessScenario {
    pub title: String,
    pub steps: Vec<ScenarioStep>,
}

impl AccessScenario {
    pub fn new(title: impl Into<String>) -> Self {
        Self {
            title: title.into(),
            steps: Vec::new(),
        }
    }

    /// Compose another scenario's steps into this scenario.
    pub fn include(&mut self, other: &AccessScenario) -> &mut Self {
        self.steps.extend(other.steps.iter().cloned());
        self
    }

    pub fn grant(
        &mut self,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
        subject: Subject,
    ) -> &mut Self {
        self.steps.push(ScenarioStep::Grant {
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
            subject,
            expires_in: None,
        });
        self
    }

    pub fn grant_expiring(
        &mut self,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
        subject: Subject,
        duration: impl Into<String>,
    ) -> &mut Self {
        self.steps.push(ScenarioStep::Grant {
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
            subject,
            expires_in: Some(duration.into()),
        });
        self
    }

    pub fn revoke(
        &mut self,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
        subject: Subject,
    ) -> &mut Self {
        self.steps.push(ScenarioStep::Revoke {
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
            subject,
        });
        self
    }

    pub fn set_fk(
        &mut self,
        entity: impl Into<String>,
        id: impl Into<String>,
        relation: impl Into<String>,
        target_entity: impl Into<String>,
        target_id: Option<&str>,
    ) -> &mut Self {
        self.steps.push(ScenarioStep::SetFk {
            entity: entity.into(),
            id: id.into(),
            relation: relation.into(),
            target_entity: target_entity.into(),
            target_id: target_id.map(ToOwned::to_owned),
        });
        self
    }

    pub fn advance_time(&mut self, duration: impl Into<String>) -> &mut Self {
        self.steps.push(ScenarioStep::AdvanceTime(duration.into()));
        self
    }

    pub fn expect_can(
        &mut self,
        actor: Actor,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        permission: impl Into<String>,
    ) -> &mut Self {
        self.steps.push(ScenarioStep::ExpectCan {
            actor,
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            permission: permission.into(),
        });
        self
    }

    pub fn expect_cannot(
        &mut self,
        actor: Actor,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        permission: impl Into<String>,
    ) -> &mut Self {
        self.steps.push(ScenarioStep::ExpectCannot {
            actor,
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            permission: permission.into(),
        });
        self
    }

    pub fn expect_visible(
        &mut self,
        actor: Actor,
        resource_kind: impl Into<String>,
        permission: impl Into<String>,
        expected_ids: &[&str],
    ) -> &mut Self {
        self.steps.push(ScenarioStep::ExpectVisible {
            actor,
            resource_kind: resource_kind.into(),
            permission: permission.into(),
            expected_ids: expected_ids.iter().map(|s| (*s).into()).collect(),
        });
        self
    }
}

/// Execute an [`AccessScenario`] against any [`AccessStore`] implementation.
pub fn prove_scenario<S: AccessStore>(
    model: &AccessModel,
    store: S,
    scenario: &AccessScenario,
) -> Result<(), AccessFailure> {
    let mut harness = AccessHarness::with_store(model, store);
    for step in &scenario.steps {
        let res = match step {
            ScenarioStep::Grant {
                resource_kind,
                resource_id,
                relation,
                subject,
                expires_in,
            } => {
                let mut builder = harness.grant(resource_kind, resource_id, relation);
                if let Some(dur) = expires_in {
                    builder = builder.expiring_in(dur)?;
                }
                builder.to_subject(subject.clone())
            }
            ScenarioStep::Revoke {
                resource_kind,
                resource_id,
                relation,
                subject,
            } => harness
                .revoke(resource_kind, resource_id, relation)
                .from_subject(subject.clone()),
            ScenarioStep::SetFk {
                entity,
                id,
                relation,
                target_entity,
                target_id,
            } => harness.set_fk(entity, id, relation, target_entity, target_id.as_deref()),
            ScenarioStep::AdvanceTime(dur) => harness.advance_time(dur),
            ScenarioStep::ExpectCan {
                actor,
                resource_kind,
                resource_id,
                permission,
            } => harness.check_can(actor, resource_kind, resource_id, permission),
            ScenarioStep::ExpectCannot {
                actor,
                resource_kind,
                resource_id,
                permission,
            } => harness.check_cannot(actor, resource_kind, resource_id, permission),
            ScenarioStep::ExpectVisible {
                actor,
                resource_kind,
                permission,
                expected_ids,
            } => {
                let refs: Vec<&str> = expected_ids.iter().map(String::as_str).collect();
                harness.check_visible(actor, resource_kind, permission, &refs)
            }
        };
        if let Err(err) = res {
            return Err(AccessFailure::new(format!(
                "Scenario \"{}\" failed:\n{}",
                scenario.title, err
            )));
        }
    }
    Ok(())
}

/// Assert in a test that `actor` holds `permission` on `(resource_kind, resource_id)`,
/// printing the full recursive decision tree on failure.
#[macro_export]
macro_rules! assert_can {
    ($harness:expr, $actor:expr, $kind:expr, $id:expr, $perm:expr $(,)?) => {
        if let Err(err) = $harness.check_can($actor, $kind, $id, $perm) {
            panic!("{err}");
        }
    };
}

/// Assert in a test that `actor` does NOT hold `permission` on `(resource_kind, resource_id)`.
#[macro_export]
macro_rules! assert_cannot {
    ($harness:expr, $actor:expr, $kind:expr, $id:expr, $perm:expr $(,)?) => {
        if let Err(err) = $harness.check_cannot($actor, $kind, $id, $perm) {
            panic!("{err}");
        }
    };
}

/// Assert in a test that `actor`'s visible resource IDs match `expected_ids`.
#[macro_export]
macro_rules! assert_visible {
    ($harness:expr, $actor:expr, $kind:expr, $perm:expr, $expected:expr $(,)?) => {
        if let Err(err) = $harness.check_visible($actor, $kind, $perm, $expected) {
            panic!("{err}");
        }
    };
}

/// Assert in a test that a full actor × permission matrix matches, printing a diff table on mismatch.
#[macro_export]
macro_rules! assert_matrix {
    ($harness:expr, $kind:expr, $id:expr, $perms:expr, $cases:expr $(,)?) => {
        if let Err(err) = $harness.check_matrix($kind, $id, $perms, $cases) {
            panic!("{err}");
        }
    };
}

/// Execute a composable [`AccessScenario`] in a test against `store`.
#[macro_export]
macro_rules! assert_scenario {
    ($model:expr, $store:expr, $scenario:expr $(,)?) => {
        if let Err(err) = $crate::testing::prove_scenario($model, $store, $scenario) {
            panic!("{err}");
        }
    };
}
