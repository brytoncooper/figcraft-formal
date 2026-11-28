//! Verified ReBAC evaluator matching `DadsAccess.Semantics` (all 27 Lean 4 theorems).

use std::collections::{HashMap, HashSet, VecDeque};

use crate::model::{AccessModel, Actor, Expr, Subject};
use crate::store::InMemoryStore;

/// One structured step in a server-side authorization trace (never leaked to unauthorized clients;
/// HTTP edge returns fail-closed `404` per ADR-0002).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplainStep {
    pub entity: String,
    pub id: String,
    pub permission: String,
    pub allowed: bool,
    pub detail: String,
}

/// Result of [`Authorizer::explain`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decision {
    pub allowed: bool,
    pub steps: Vec<ExplainStep>,
}

/// Per-evaluation context shared across recursive checks and fixed-point iterations.
struct EvalCtx<'a> {
    ns: &'a str,
    actor: &'a Actor,
    reachable: &'a HashSet<(String, String, String)>,
    now: u64,
}

/// Embedded pure-Rust ReBAC evaluator over an [`AccessModel`] and [`InMemoryStore`].
pub struct Authorizer<'a> {
    model: &'a AccessModel,
    store: &'a InMemoryStore,
}

impl<'a> Authorizer<'a> {
    pub fn new(model: &'a AccessModel, store: &'a InMemoryStore) -> Self {
        Self { model, store }
    }

    /// Point check: does `actor` hold `permission` on `(resource_kind, resource_id)` in `ns` at `now`?
    /// Fail-closed: unknown permissions always return `false`.
    pub fn check(
        &self,
        ns: &str,
        actor: &Actor,
        resource_kind: &str,
        resource_id: &str,
        permission: &str,
        now: u64,
    ) -> bool {
        if self
            .model
            .find_permission(resource_kind, permission)
            .is_none()
        {
            return false;
        }
        let reachable = self.subject_reachable(ns, actor, now);
        let ctx = EvalCtx {
            ns,
            actor,
            reachable: &reachable,
            now,
        };
        if !self.model.has_permission_cycles() {
            let mut memo = HashMap::new();
            self.eval_acyclic(&ctx, resource_kind, resource_id, permission, &mut memo)
        } else {
            let table = self.tabulate_fixed_point(
                &ctx,
                &[(resource_kind.to_string(), resource_id.to_string())],
            );
            table
                .get(&(
                    resource_kind.to_string(),
                    resource_id.to_string(),
                    permission.to_string(),
                ))
                .copied()
                .unwrap_or(false)
        }
    }

    /// Batch point checks reusing the same reverse userset reachability set and memo table.
    pub fn check_many(
        &self,
        ns: &str,
        actor: &Actor,
        queries: &[(&str, &str, &str)], // (resource_kind, resource_id, permission)
        now: u64,
    ) -> Vec<bool> {
        let reachable = self.subject_reachable(ns, actor, now);
        let ctx = EvalCtx {
            ns,
            actor,
            reachable: &reachable,
            now,
        };
        if !self.model.has_permission_cycles() {
            let mut memo = HashMap::new();
            queries
                .iter()
                .map(|&(rk, rid, perm)| {
                    if self.model.find_permission(rk, perm).is_none() {
                        false
                    } else {
                        self.eval_acyclic(&ctx, rk, rid, perm, &mut memo)
                    }
                })
                .collect()
        } else {
            let extra: Vec<(String, String)> = queries
                .iter()
                .map(|&(rk, rid, _)| (rk.to_string(), rid.to_string()))
                .collect();
            let table = self.tabulate_fixed_point(&ctx, &extra);
            queries
                .iter()
                .map(|&(rk, rid, perm)| {
                    table
                        .get(&(rk.to_string(), rid.to_string(), perm.to_string()))
                        .copied()
                        .unwrap_or(false)
                })
                .collect()
        }
    }

    /// Reverse lookup (`lookupResources`): returns every ID in `candidates` for which `check` holds.
    pub fn lookup_resources(
        &self,
        ns: &str,
        actor: &Actor,
        resource_kind: &str,
        permission: &str,
        candidates: &[String],
        now: u64,
    ) -> Vec<String> {
        if self
            .model
            .find_permission(resource_kind, permission)
            .is_none()
        {
            return Vec::new();
        }
        let reachable = self.subject_reachable(ns, actor, now);
        let ctx = EvalCtx {
            ns,
            actor,
            reachable: &reachable,
            now,
        };
        if !self.model.has_permission_cycles() {
            let mut memo = HashMap::new();
            candidates
                .iter()
                .filter(|id| self.eval_acyclic(&ctx, resource_kind, id, permission, &mut memo))
                .cloned()
                .collect()
        } else {
            let extra: Vec<(String, String)> = candidates
                .iter()
                .map(|id| (resource_kind.to_string(), id.clone()))
                .collect();
            let table = self.tabulate_fixed_point(&ctx, &extra);
            candidates
                .iter()
                .filter(|id| {
                    table
                        .get(&(
                            resource_kind.to_string(),
                            (*id).clone(),
                            permission.to_string(),
                        ))
                        .copied()
                        .unwrap_or(false)
                })
                .cloned()
                .collect()
        }
    }

    /// Subject lookup (`lookupSubjects`): returns every candidate subject ID of `subject_kind` holding `permission`.
    pub fn lookup_subjects(
        &self,
        ns: &str,
        resource: (&str, &str),
        permission: &str,
        subject_kind: &str,
        candidate_subjects: &[String],
        now: u64,
    ) -> Vec<String> {
        let (resource_kind, resource_id) = resource;
        if self
            .model
            .find_permission(resource_kind, permission)
            .is_none()
        {
            return Vec::new();
        }
        candidate_subjects
            .iter()
            .filter(|sid| {
                let actor = Actor::new(subject_kind, (*sid).as_str());
                self.check(ns, &actor, resource_kind, resource_id, permission, now)
            })
            .cloned()
            .collect()
    }

    /// Diagnostic explanation trace for logging / `onDenied` hooks.
    pub fn explain(
        &self,
        ns: &str,
        actor: &Actor,
        resource_kind: &str,
        resource_id: &str,
        permission: &str,
        now: u64,
    ) -> Decision {
        let allowed = self.check(ns, actor, resource_kind, resource_id, permission, now);
        let detail = if self
            .model
            .find_permission(resource_kind, permission)
            .is_none()
        {
            format!("fail-closed: undeclared permission {resource_kind}#{permission}")
        } else if allowed {
            format!(
                "granted {resource_kind}:{resource_id}#{permission} to {}:{}",
                actor.kind, actor.id
            )
        } else {
            format!(
                "denied {resource_kind}:{resource_id}#{permission} to {}:{}",
                actor.kind, actor.id
            )
        };
        Decision {
            allowed,
            steps: vec![ExplainStep {
                entity: resource_kind.to_string(),
                id: resource_id.to_string(),
                permission: permission.to_string(),
                allowed,
                detail,
            }],
        }
    }

    /// Reverse BFS computing `subjectReachable`: all `(entity, id, rel)` tuples reachable from
    /// `actor` (direct, wildcard, column-FK, or recursive `SubjectSet`), cycle-safe.
    fn subject_reachable(
        &self,
        ns: &str,
        actor: &Actor,
        now: u64,
    ) -> HashSet<(String, String, String)> {
        let mut reached: HashSet<(String, String, String)> = HashSet::new();
        let mut queue: VecDeque<(String, String, String)> = VecDeque::new();

        let direct_subj = Subject::direct(actor.kind.clone(), actor.id.clone());
        let wild_subj = Subject::wildcard(actor.kind.clone());

        for t in self
            .store
            .tuples_for_subject(ns, &direct_subj, now)
            .chain(self.store.tuples_for_subject(ns, &wild_subj, now))
        {
            let node = (
                t.resource_kind.clone(),
                t.resource_id.clone(),
                t.relation.clone(),
            );
            if reached.insert(node.clone()) {
                queue.push_back(node);
            }
        }
        for hit in self.store.fk_direct_hits(ns, actor) {
            if reached.insert(hit.clone()) {
                queue.push_back(hit);
            }
        }

        while let Some((sk, sid, srel)) = queue.pop_front() {
            let ss = Subject::subject_set(sk, sid, srel);
            for t in self.store.tuples_for_subject(ns, &ss, now) {
                let next = (
                    t.resource_kind.clone(),
                    t.resource_id.clone(),
                    t.relation.clone(),
                );
                if reached.insert(next.clone()) {
                    queue.push_back(next);
                }
            }
        }
        reached
    }

    /// Fast-path memoized evaluation for acyclic permission graphs (e.g. `org -> team -> project -> file`).
    fn eval_acyclic(
        &self,
        ctx: &EvalCtx<'_>,
        entity: &str,
        id: &str,
        permission: &str,
        memo: &mut HashMap<(String, String, String), bool>,
    ) -> bool {
        let key = (entity.to_string(), id.to_string(), permission.to_string());
        if let Some(&cached) = memo.get(&key) {
            return cached;
        }
        let Some(defn) = self.model.find_permission(entity, permission) else {
            memo.insert(key, false);
            return false;
        };
        let result = self.eval_expr_acyclic(ctx, entity, id, &defn.expr, memo);
        memo.insert(key, result);
        result
    }

    fn eval_expr_acyclic(
        &self,
        ctx: &EvalCtx<'_>,
        entity: &str,
        id: &str,
        expr: &Expr,
        memo: &mut HashMap<(String, String, String), bool>,
    ) -> bool {
        match expr {
            Expr::Rel(rel) => {
                ctx.reachable
                    .contains(&(entity.to_string(), id.to_string(), rel.clone()))
                    || self
                        .store
                        .direct_member(ctx.ns, ctx.actor, entity, id, rel, ctx.now)
            }
            Expr::AnyOf(cs) => cs
                .iter()
                .any(|c| self.eval_expr_acyclic(ctx, entity, id, c, memo)),
            Expr::AllOf(cs) => cs
                .iter()
                .all(|c| self.eval_expr_acyclic(ctx, entity, id, c, memo)),
            Expr::Exclude { include, exclude } => {
                self.eval_expr_acyclic(ctx, entity, id, include, memo)
                    && !self.eval_expr_acyclic(ctx, entity, id, exclude, memo)
            }
            Expr::Through { relation, targets } => {
                let edges = self
                    .store
                    .direct_entity_edges(ctx.ns, entity, id, relation, ctx.now);
                edges.iter().any(|(sk, sid)| {
                    targets.iter().any(|t| {
                        t.entity == *sk
                            && self.eval_acyclic(ctx, &t.entity, sid, &t.permission, memo)
                    })
                })
            }
            Expr::ThroughAll { relation, targets } => {
                let edges = self
                    .store
                    .direct_entity_edges(ctx.ns, entity, id, relation, ctx.now);
                !edges.is_empty()
                    && edges.iter().all(|(sk, sid)| {
                        targets.iter().any(|t| {
                            t.entity == *sk
                                && self.eval_acyclic(ctx, &t.entity, sid, &t.permission, memo)
                        })
                    })
            }
        }
    }

    /// Exact Kleene least-fixed-point iteration matching `DadsAccess.Oracle.tabulateCheck`
    /// for schemas with cyclic permission arrows (recursive folders, mutually recursive entities).
    fn tabulate_fixed_point(
        &self,
        ctx: &EvalCtx<'_>,
        extra: &[(String, String)],
    ) -> HashMap<(String, String, String), bool> {
        let mut nodes = self.store.all_nodes_in_namespace(ctx.ns);
        for (e, id) in extra {
            nodes.insert((e.clone(), id.clone()));
        }
        let mut keys: Vec<(String, String, String)> = Vec::new();
        for p in &self.model.permissions {
            for (e, id) in &nodes {
                if *e == p.entity {
                    keys.push((e.clone(), id.clone(), p.name.clone()));
                }
            }
        }
        let max_steps = keys.len() + 1;
        let mut cur: HashMap<(String, String, String), bool> = HashMap::with_capacity(keys.len());
        for _ in 0..max_steps {
            let mut next = HashMap::with_capacity(keys.len());
            let mut changed = false;
            for (e, id, perm) in &keys {
                let v = match self.model.find_permission(e, perm) {
                    None => false,
                    Some(defn) => self.eval_expr_with(ctx, &cur, e, id, &defn.expr),
                };
                let prev = cur
                    .get(&(e.clone(), id.clone(), perm.clone()))
                    .copied()
                    .unwrap_or(false);
                if v != prev {
                    changed = true;
                }
                next.insert((e.clone(), id.clone(), perm.clone()), v);
            }
            cur = next;
            if !changed {
                break;
            }
        }
        cur
    }

    fn eval_expr_with(
        &self,
        ctx: &EvalCtx<'_>,
        prev: &HashMap<(String, String, String), bool>,
        entity: &str,
        id: &str,
        expr: &Expr,
    ) -> bool {
        match expr {
            Expr::Rel(rel) => {
                ctx.reachable
                    .contains(&(entity.to_string(), id.to_string(), rel.clone()))
                    || self
                        .store
                        .direct_member(ctx.ns, ctx.actor, entity, id, rel, ctx.now)
            }
            Expr::AnyOf(cs) => cs
                .iter()
                .any(|c| self.eval_expr_with(ctx, prev, entity, id, c)),
            Expr::AllOf(cs) => cs
                .iter()
                .all(|c| self.eval_expr_with(ctx, prev, entity, id, c)),
            Expr::Exclude { include, exclude } => {
                self.eval_expr_with(ctx, prev, entity, id, include)
                    && !self.eval_expr_with(ctx, prev, entity, id, exclude)
            }
            Expr::Through { relation, targets } => {
                let edges = self
                    .store
                    .direct_entity_edges(ctx.ns, entity, id, relation, ctx.now);
                edges.iter().any(|(sk, sid)| {
                    targets.iter().any(|t| {
                        t.entity == *sk
                            && prev
                                .get(&(t.entity.clone(), sid.clone(), t.permission.clone()))
                                .copied()
                                .unwrap_or(false)
                    })
                })
            }
            Expr::ThroughAll { relation, targets } => {
                let edges = self
                    .store
                    .direct_entity_edges(ctx.ns, entity, id, relation, ctx.now);
                !edges.is_empty()
                    && edges.iter().all(|(sk, sid)| {
                        targets.iter().any(|t| {
                            t.entity == *sk
                                && prev
                                    .get(&(t.entity.clone(), sid.clone(), t.permission.clone()))
                                    .copied()
                                    .unwrap_or(false)
                        })
                    })
            }
        }
    }
}
