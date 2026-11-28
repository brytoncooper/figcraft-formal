//! Transactional tuple + direct-FK column store ("one guest list").
//!
//! Models single-transaction grants, revocations, and application foreign-key updates with
//! zero outbox lag. Concrete SQLite, PostgreSQL, or MySQL adapters implement [`AccessStore`].

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::model::{AccessModel, Actor, Subject, Tuple, ValidationError};

/// Storage port implemented by [`InMemoryStore`] and pluggable SQLite/Postgres/MySQL backends.
pub trait AccessStore {
    /// Validate and atomically commit a transaction.
    fn commit(&mut self, model: &AccessModel, tx: Transaction) -> Result<u64, ValidationError>;

    /// Active tuples matching `(ns, subject)` at `now`.
    fn active_tuples_for_subject(&self, ns: &str, subject: &Subject, now: u64) -> Vec<Tuple>;

    /// Active direct entity edges `(target_kind, target_id)` from `(ns, entity, id, rel)` at `now`,
    /// merging both dynamic tuples and column-backed FKs.
    fn direct_entity_edges(
        &self,
        ns: &str,
        entity: &str,
        id: &str,
        rel: &str,
        now: u64,
    ) -> Vec<(String, String)>;

    /// Direct membership check for `(ns, entity, id, rel)` against `actor` or `actor.kind:*` at `now`.
    fn direct_member(
        &self,
        ns: &str,
        actor: &Actor,
        entity: &str,
        id: &str,
        rel: &str,
        now: u64,
    ) -> bool;

    /// Direct `(entity, id, relation)` hits whose column-backed FK points to `actor`.
    fn fk_direct_hits(&self, ns: &str, actor: &Actor) -> Vec<(String, String, String)>;

    /// All `(entity, id)` nodes present in `ns` (for cyclic fixed-point evaluation).
    fn all_nodes_in_namespace(&self, ns: &str) -> HashSet<(String, String)>;

    /// Distinct resource IDs of `resource_kind` stored in `ns` (sorted deterministically).
    fn known_resource_ids(&self, ns: &str, resource_kind: &str) -> Vec<String>;

    /// Optional diagnostic lookup of tuples on `(ns, entity, id, rel)` regardless of expiry,
    /// used only by the explainer to report "expired 1h ago" witnesses.
    fn all_tuples_for_resource_rel(
        &self,
        _ns: &str,
        _entity: &str,
        _id: &str,
        _rel: &str,
    ) -> Vec<Tuple> {
        Vec::new()
    }
}

/// Staged write operation inside an atomic [`Transaction`].
#[derive(Clone, Debug)]
pub enum WriteOp {
    Grant(Tuple),
    Revoke {
        namespace: String,
        resource_kind: String,
        resource_id: String,
        relation: String,
        subject: Subject,
    },
    SetFk {
        namespace: String,
        entity: String,
        id: String,
        relation: String,
        target_entity: String,
        target_id: Option<String>,
    },
}

/// Atomic batch of grants, revocations, and FK updates that either commit together or roll back.
#[derive(Clone, Debug, Default)]
pub struct Transaction {
    ops: Vec<WriteOp>,
}

impl Transaction {
    pub fn new() -> Self {
        Self { ops: Vec::new() }
    }

    pub fn grant(&mut self, tuple: Tuple) -> &mut Self {
        self.ops.push(WriteOp::Grant(tuple));
        self
    }

    pub fn revoke(
        &mut self,
        namespace: impl Into<String>,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
        subject: Subject,
    ) -> &mut Self {
        self.ops.push(WriteOp::Revoke {
            namespace: namespace.into(),
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
            subject,
        });
        self
    }

    pub fn set_fk(
        &mut self,
        namespace: impl Into<String>,
        entity: impl Into<String>,
        id: impl Into<String>,
        relation: impl Into<String>,
        target_entity: impl Into<String>,
        target_id: Option<String>,
    ) -> &mut Self {
        self.ops.push(WriteOp::SetFk {
            namespace: namespace.into(),
            entity: entity.into(),
            id: id.into(),
            relation: relation.into(),
            target_entity: target_entity.into(),
            target_id,
        });
        self
    }

    pub fn ops(&self) -> &[WriteOp] {
        &self.ops
    }
}

type ResourceKey = (String, String, String, String);
type SubjectKey = (String, Subject);
type FkKey = (String, String, String, String);
type FkTargetKey = (String, String, String);

/// Indexed in-memory store holding dynamic tuples and direct-FK column links.
#[derive(Clone, Debug, Default)]
pub struct InMemoryStore {
    tuples: Vec<Tuple>,
    by_resource_rel: HashMap<ResourceKey, Vec<usize>>,
    by_subject: HashMap<SubjectKey, Vec<usize>>,
    fk_columns: HashMap<FkKey, (String, String)>,
    fk_by_target: HashMap<FkTargetKey, HashSet<(String, String, String)>>,
    revision: u64,
}

impl InMemoryStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn len(&self) -> usize {
        self.tuples.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tuples.is_empty()
    }

    /// Validate and atomically commit all operations in `tx`, or leave the store completely untouched.
    pub fn commit(&mut self, model: &AccessModel, tx: Transaction) -> Result<u64, ValidationError> {
        for op in &tx.ops {
            if let WriteOp::Grant(t) = op {
                model.validate_tuple(t)?;
            }
        }
        let mut rebuilt = false;
        for op in tx.ops {
            match op {
                WriteOp::Grant(t) => self.push_tuple_unchecked(t),
                WriteOp::Revoke {
                    namespace,
                    resource_kind,
                    resource_id,
                    relation,
                    subject,
                } => {
                    let before = self.tuples.len();
                    self.tuples.retain(|t| {
                        !(t.namespace == namespace
                            && t.resource_kind == resource_kind
                            && t.resource_id == resource_id
                            && t.relation == relation
                            && t.subject == subject)
                    });
                    if self.tuples.len() != before {
                        rebuilt = true;
                    }
                }
                WriteOp::SetFk {
                    namespace,
                    entity,
                    id,
                    relation,
                    target_entity,
                    target_id,
                } => {
                    self.apply_fk(namespace, entity, id, relation, target_entity, target_id);
                }
            }
        }
        if rebuilt {
            self.rebuild_indexes();
        }
        self.revision = self.revision.saturating_add(1);
        Ok(self.revision)
    }

    /// Insert a tuple without validation (used by differential fuzzing against raw oracle inputs).
    pub fn insert_unchecked(&mut self, tuple: Tuple) {
        self.push_tuple_unchecked(tuple);
        self.revision = self.revision.saturating_add(1);
    }

    /// Directly set or clear a column-backed FK without building a transaction.
    pub fn set_fk(
        &mut self,
        namespace: impl Into<String>,
        entity: impl Into<String>,
        id: impl Into<String>,
        relation: impl Into<String>,
        target_entity: impl Into<String>,
        target_id: Option<String>,
    ) {
        self.apply_fk(
            namespace.into(),
            entity.into(),
            id.into(),
            relation.into(),
            target_entity.into(),
            target_id,
        );
        self.revision = self.revision.saturating_add(1);
    }

    /// Distinct resource IDs of `resource_kind` stored in `ns` (sorted deterministically).
    pub fn known_resource_ids(&self, ns: &str, resource_kind: &str) -> Vec<String> {
        AccessStore::known_resource_ids(self, ns, resource_kind)
    }

    fn apply_fk(
        &mut self,
        namespace: String,
        entity: String,
        id: String,
        relation: String,
        target_entity: String,
        target_id: Option<String>,
    ) {
        let key = (
            namespace.clone(),
            entity.clone(),
            id.clone(),
            relation.clone(),
        );
        let entry_val = (entity, id, relation);
        if let Some((old_te, old_tid)) = self.fk_columns.remove(&key) {
            let old_tkey = (namespace.clone(), old_te, old_tid);
            if let Some(set) = self.fk_by_target.get_mut(&old_tkey) {
                set.remove(&entry_val);
                if set.is_empty() {
                    self.fk_by_target.remove(&old_tkey);
                }
            }
        }
        if let Some(tid) = target_id {
            let tkey = (namespace, target_entity.clone(), tid.clone());
            self.fk_columns.insert(key, (target_entity, tid));
            self.fk_by_target.entry(tkey).or_default().insert(entry_val);
        }
    }

    fn push_tuple_unchecked(&mut self, tuple: Tuple) {
        let idx = self.tuples.len();
        let rkey = (
            tuple.namespace.clone(),
            tuple.resource_kind.clone(),
            tuple.resource_id.clone(),
            tuple.relation.clone(),
        );
        let skey = (tuple.namespace.clone(), tuple.subject.clone());
        self.tuples.push(tuple);
        self.by_resource_rel.entry(rkey).or_default().push(idx);
        self.by_subject.entry(skey).or_default().push(idx);
    }

    fn rebuild_indexes(&mut self) {
        self.by_resource_rel.clear();
        self.by_subject.clear();
        for (idx, tuple) in self.tuples.iter().enumerate() {
            let rkey = (
                tuple.namespace.clone(),
                tuple.resource_kind.clone(),
                tuple.resource_id.clone(),
                tuple.relation.clone(),
            );
            let skey = (tuple.namespace.clone(), tuple.subject.clone());
            self.by_resource_rel.entry(rkey).or_default().push(idx);
            self.by_subject.entry(skey).or_default().push(idx);
        }
    }
}

impl AccessStore for InMemoryStore {
    fn commit(&mut self, model: &AccessModel, tx: Transaction) -> Result<u64, ValidationError> {
        InMemoryStore::commit(self, model, tx)
    }

    fn active_tuples_for_subject(&self, ns: &str, subject: &Subject, now: u64) -> Vec<Tuple> {
        let Some(indices) = self.by_subject.get(&(ns.to_string(), subject.clone())) else {
            return Vec::new();
        };
        indices
            .iter()
            .filter_map(|&i| self.tuples.get(i).filter(|t| t.is_active(now)).cloned())
            .collect()
    }

    fn direct_entity_edges(
        &self,
        ns: &str,
        entity: &str,
        id: &str,
        rel: &str,
        now: u64,
    ) -> Vec<(String, String)> {
        let mut out = Vec::new();
        let key = (
            ns.to_string(),
            entity.to_string(),
            id.to_string(),
            rel.to_string(),
        );
        if let Some(indices) = self.by_resource_rel.get(&key) {
            for &idx in indices {
                if let Some(t) = self.tuples.get(idx)
                    && t.is_active(now)
                    && let Subject::Direct { kind, id: tid } = &t.subject
                {
                    out.push((kind.clone(), tid.clone()));
                }
            }
        }
        if let Some((tk, tid)) = self.fk_columns.get(&key) {
            out.push((tk.clone(), tid.clone()));
        }
        out
    }

    fn direct_member(
        &self,
        ns: &str,
        actor: &Actor,
        entity: &str,
        id: &str,
        rel: &str,
        now: u64,
    ) -> bool {
        let key = (
            ns.to_string(),
            entity.to_string(),
            id.to_string(),
            rel.to_string(),
        );
        if let Some((tk, tid)) = self.fk_columns.get(&key)
            && tk == &actor.kind
            && tid == &actor.id
        {
            return true;
        }
        if let Some(indices) = self.by_resource_rel.get(&key) {
            for &idx in indices {
                if let Some(t) = self.tuples.get(idx)
                    && t.is_active(now)
                {
                    match &t.subject {
                        Subject::Direct { kind, id: sid }
                            if kind == &actor.kind && sid == &actor.id =>
                        {
                            return true;
                        }
                        Subject::Wildcard { kind } if kind == &actor.kind => return true,
                        _ => {}
                    }
                }
            }
        }
        false
    }

    fn fk_direct_hits(&self, ns: &str, actor: &Actor) -> Vec<(String, String, String)> {
        let tkey = (ns.to_string(), actor.kind.clone(), actor.id.clone());
        self.fk_by_target
            .get(&tkey)
            .map(|set| set.iter().cloned().collect())
            .unwrap_or_default()
    }

    fn all_nodes_in_namespace(&self, ns: &str) -> HashSet<(String, String)> {
        let mut nodes = HashSet::new();
        for t in &self.tuples {
            if t.namespace != ns {
                continue;
            }
            nodes.insert((t.resource_kind.clone(), t.resource_id.clone()));
            match &t.subject {
                Subject::Direct { kind, id } | Subject::SubjectSet { kind, id, .. } => {
                    nodes.insert((kind.clone(), id.clone()));
                }
                Subject::Wildcard { .. } => {}
            }
        }
        for ((fns, entity, id, _), (tk, tid)) in &self.fk_columns {
            if fns == ns {
                nodes.insert((entity.clone(), id.clone()));
                nodes.insert((tk.clone(), tid.clone()));
            }
        }
        nodes
    }

    fn known_resource_ids(&self, ns: &str, resource_kind: &str) -> Vec<String> {
        let mut ids = BTreeSet::new();
        for t in &self.tuples {
            if t.namespace == ns && t.resource_kind == resource_kind {
                ids.insert(t.resource_id.clone());
            }
        }
        for (fns, entity, id, _) in self.fk_columns.keys() {
            if fns == ns && entity == resource_kind {
                ids.insert(id.clone());
            }
        }
        ids.into_iter().collect()
    }

    fn all_tuples_for_resource_rel(
        &self,
        ns: &str,
        entity: &str,
        id: &str,
        rel: &str,
    ) -> Vec<Tuple> {
        let key = (
            ns.to_string(),
            entity.to_string(),
            id.to_string(),
            rel.to_string(),
        );
        let Some(indices) = self.by_resource_rel.get(&key) else {
            return Vec::new();
        };
        indices
            .iter()
            .filter_map(|&i| self.tuples.get(i).cloned())
            .collect()
    }
}
