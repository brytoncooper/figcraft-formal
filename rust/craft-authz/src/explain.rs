//! Recursive permission decision-tree explainer (`ALLOW` / `DENY` / `BLOCKED` / expired witnesses).

use std::collections::HashSet;
use std::fmt;

use crate::engine::Authorizer;
use crate::model::{Actor, Expr, Subject};
use crate::store::AccessStore;

/// Outcome at one node in a [`PermissionTrace`] tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceOutcome {
    Allow,
    Deny,
    Blocked,
}

impl fmt::Display for TraceOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allow => f.write_str("ALLOW"),
            Self::Deny => f.write_str("DENY"),
            Self::Blocked => f.write_str("BLOCKED"),
        }
    }
}

/// One node in a permission decision explanation tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermissionTrace {
    pub label: String,
    pub outcome: TraceOutcome,
    pub detail: Option<String>,
    pub children: Vec<PermissionTrace>,
}

/// Full decision + human-readable explanation tree for a single permission check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermissionExplanation {
    pub actor: Actor,
    pub resource_kind: String,
    pub resource_id: String,
    pub permission: String,
    pub allowed: bool,
    pub trace: PermissionTrace,
}

impl PermissionExplanation {
    /// Render the full decision tree as readable multiline diagnostic text.
    pub fn format_text(&self) -> String {
        let header = format!(
            "{} on {}:{}#{} => {}",
            self.actor,
            self.resource_kind,
            self.resource_id,
            self.permission,
            if self.allowed { "ALLOW" } else { "DENY" }
        );
        let mut lines = vec![header];
        render_trace_node(&self.trace, "", true, true, &mut lines);
        lines.join("\n")
    }
}

impl fmt::Display for PermissionExplanation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_text())
    }
}

fn render_trace_node(
    node: &PermissionTrace,
    prefix: &str,
    is_last: bool,
    is_root: bool,
    lines: &mut Vec<String>,
) {
    let connector = if is_root {
        "  ".to_string()
    } else {
        format!("{prefix}{}", if is_last { "└── " } else { "├── " })
    };
    let detail_suffix = match &node.detail {
        Some(d) => format!(" ({d})"),
        None => String::new(),
    };
    lines.push(format!(
        "{connector}{} -> {}{detail_suffix}",
        node.label, node.outcome
    ));

    let child_prefix = if is_root {
        "  ".to_string()
    } else {
        format!("{prefix}{}", if is_last { "    " } else { "│   " })
    };
    let count = node.children.len();
    for (idx, child) in node.children.iter().enumerate() {
        render_trace_node(child, &child_prefix, idx + 1 == count, false, lines);
    }
}

/// Format an elapsed duration in seconds cleanly (e.g. `1h`, `30m`, `2d`, `45s`).
pub(crate) fn format_elapsed_secs(secs: u64) -> String {
    if secs == 0 {
        return "0s".to_string();
    }
    if secs.is_multiple_of(86_400) {
        return format!("{}d", secs / 86_400);
    }
    if secs.is_multiple_of(3_600) {
        return format!("{}h", secs / 3_600);
    }
    if secs.is_multiple_of(60) {
        return format!("{}m", secs / 60);
    }
    format!("{secs}s")
}

struct TraceCtx<'a, S: AccessStore + ?Sized> {
    auth: &'a Authorizer<'a, S>,
    ns: &'a str,
    actor: &'a Actor,
    reachable: HashSet<(String, String, String)>,
    now: u64,
    stack: HashSet<(String, String, String)>,
}

/// Evaluate a permission query and construct its full decision explanation tree.
pub(crate) fn explain_query<S: AccessStore + ?Sized>(
    auth: &Authorizer<'_, S>,
    ns: &str,
    actor: &Actor,
    resource_kind: &str,
    resource_id: &str,
    permission: &str,
    now: u64,
) -> PermissionExplanation {
    let allowed = auth.check(ns, actor, resource_kind, resource_id, permission, now);
    if auth
        .model()
        .find_permission(resource_kind, permission)
        .is_none()
    {
        return PermissionExplanation {
            actor: actor.clone(),
            resource_kind: resource_kind.to_string(),
            resource_id: resource_id.to_string(),
            permission: permission.to_string(),
            allowed: false,
            trace: PermissionTrace {
                label: permission.to_string(),
                outcome: TraceOutcome::Deny,
                detail: Some(format!(
                    "unknown permission \"{permission}\" on \"{resource_kind}\""
                )),
                children: Vec::new(),
            },
        };
    }

    let reachable = auth.subject_reachable(ns, actor, now);
    let mut ctx = TraceCtx {
        auth,
        ns,
        actor,
        reachable,
        now,
        stack: HashSet::new(),
    };
    let trace = trace_permission(&mut ctx, resource_kind, resource_id, permission);
    PermissionExplanation {
        actor: actor.clone(),
        resource_kind: resource_kind.to_string(),
        resource_id: resource_id.to_string(),
        permission: permission.to_string(),
        allowed,
        trace,
    }
}

fn trace_permission<S: AccessStore + ?Sized>(
    ctx: &mut TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    permission: &str,
) -> PermissionTrace {
    let key = (entity.to_string(), id.to_string(), permission.to_string());
    if ctx.stack.contains(&key) {
        let allowed = ctx
            .auth
            .check(ctx.ns, ctx.actor, entity, id, permission, ctx.now);
        return PermissionTrace {
            label: format!("{entity}:{id}#{permission}"),
            outcome: if allowed {
                TraceOutcome::Allow
            } else {
                TraceOutcome::Deny
            },
            detail: Some("cycle visited".to_string()),
            children: Vec::new(),
        };
    }
    let Some(defn) = ctx.auth.model().find_permission(entity, permission) else {
        return PermissionTrace {
            label: permission.to_string(),
            outcome: TraceOutcome::Deny,
            detail: Some(format!(
                "unknown permission \"{permission}\" on \"{entity}\""
            )),
            children: Vec::new(),
        };
    };

    ctx.stack.insert(key.clone());
    let inner = trace_expr(ctx, entity, id, &defn.expr);
    ctx.stack.remove(&key);

    let allowed = ctx
        .auth
        .check(ctx.ns, ctx.actor, entity, id, permission, ctx.now);
    PermissionTrace {
        label: format!("{permission} = {}", defn.expr.describe()),
        outcome: if allowed {
            TraceOutcome::Allow
        } else {
            TraceOutcome::Deny
        },
        detail: inner.detail,
        children: inner.children,
    }
}

fn trace_expr<S: AccessStore + ?Sized>(
    ctx: &mut TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    expr: &Expr,
) -> PermissionTrace {
    match expr {
        Expr::Rel(rel) => trace_rel(ctx, entity, id, rel),
        Expr::AnyOf(cs) => {
            let children: Vec<PermissionTrace> =
                cs.iter().map(|c| trace_expr(ctx, entity, id, c)).collect();
            let allowed = children.iter().any(|c| c.outcome == TraceOutcome::Allow);
            PermissionTrace {
                label: expr.describe(),
                outcome: if allowed {
                    TraceOutcome::Allow
                } else {
                    TraceOutcome::Deny
                },
                detail: None,
                children,
            }
        }
        Expr::AllOf(cs) => {
            let children: Vec<PermissionTrace> =
                cs.iter().map(|c| trace_expr(ctx, entity, id, c)).collect();
            let allowed = children.iter().all(|c| c.outcome == TraceOutcome::Allow);
            PermissionTrace {
                label: expr.describe(),
                outcome: if allowed {
                    TraceOutcome::Allow
                } else {
                    TraceOutcome::Deny
                },
                detail: None,
                children,
            }
        }
        Expr::Exclude { include, exclude } => {
            trace_exclude(ctx, entity, id, expr, include, exclude)
        }
        Expr::Through { relation, targets } => {
            trace_through(ctx, entity, id, expr, relation, targets, false)
        }
        Expr::ThroughAll { relation, targets } => {
            trace_through(ctx, entity, id, expr, relation, targets, true)
        }
    }
}

fn trace_exclude<S: AccessStore + ?Sized>(
    ctx: &mut TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    expr: &Expr,
    include: &Expr,
    exclude: &Expr,
) -> PermissionTrace {
    let base = trace_expr(ctx, entity, id, include);
    let exc = trace_expr(ctx, entity, id, exclude);
    let blocked = exc.outcome == TraceOutcome::Allow;
    let annotated_exc = PermissionTrace {
        label: format!("unless({})", exc.label),
        outcome: if blocked {
            TraceOutcome::Blocked
        } else {
            TraceOutcome::Allow
        },
        detail: Some(if blocked {
            exc.detail
                .unwrap_or_else(|| "matched exclusion".to_string())
        } else {
            "not excluded".to_string()
        }),
        children: exc.children,
    };
    let allowed = base.outcome == TraceOutcome::Allow && !blocked;
    PermissionTrace {
        label: expr.describe(),
        outcome: if allowed {
            TraceOutcome::Allow
        } else {
            TraceOutcome::Deny
        },
        detail: None,
        children: vec![base, annotated_exc],
    }
}

fn trace_through<S: AccessStore + ?Sized>(
    ctx: &mut TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    expr: &Expr,
    relation: &str,
    targets: &[crate::model::ArrowTarget],
    require_all: bool,
) -> PermissionTrace {
    let edges = ctx
        .auth
        .store()
        .direct_entity_edges(ctx.ns, entity, id, relation, ctx.now);
    if edges.is_empty() {
        return PermissionTrace {
            label: expr.describe(),
            outcome: TraceOutcome::Deny,
            detail: Some(format!("no active {relation} relationship")),
            children: Vec::new(),
        };
    }

    let mut children = Vec::with_capacity(edges.len());
    let mut allow_count = 0usize;
    for (sk, sid) in &edges {
        if let Some(target) = targets.iter().find(|t| t.entity == *sk) {
            let sub = trace_permission(ctx, &target.entity, sid, &target.permission);
            let sub_ok = sub.outcome == TraceOutcome::Allow;
            if sub_ok {
                allow_count += 1;
            }
            children.push(PermissionTrace {
                label: format!("via {sk}:{sid}#{}", target.permission),
                outcome: sub.outcome,
                detail: sub.detail,
                children: sub.children,
            });
        } else {
            children.push(PermissionTrace {
                label: format!("via {sk}:{sid}"),
                outcome: TraceOutcome::Deny,
                detail: Some("target entity has no matching permission".to_string()),
                children: Vec::new(),
            });
        }
    }
    let allowed = if require_all {
        allow_count == edges.len()
    } else {
        allow_count > 0
    };
    PermissionTrace {
        label: expr.describe(),
        outcome: if allowed {
            TraceOutcome::Allow
        } else {
            TraceOutcome::Deny
        },
        detail: None,
        children,
    }
}

fn trace_rel<S: AccessStore + ?Sized>(
    ctx: &TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    rel: &str,
) -> PermissionTrace {
    let matched = ctx
        .reachable
        .contains(&(entity.to_string(), id.to_string(), rel.to_string()))
        || ctx
            .auth
            .store()
            .direct_member(ctx.ns, ctx.actor, entity, id, rel, ctx.now);
    if matched {
        let witness = find_active_witness(ctx, entity, id, rel)
            .unwrap_or_else(|| format!("{entity}:{id}#{rel}@{}", ctx.actor));
        return PermissionTrace {
            label: rel.to_string(),
            outcome: TraceOutcome::Allow,
            detail: Some(witness),
            children: Vec::new(),
        };
    }
    let detail = find_expired_witness(ctx, entity, id, rel, &mut HashSet::new())
        .unwrap_or_else(|| "no active tuple".to_string());
    PermissionTrace {
        label: rel.to_string(),
        outcome: TraceOutcome::Deny,
        detail: Some(detail),
        children: Vec::new(),
    }
}

fn find_active_witness<S: AccessStore + ?Sized>(
    ctx: &TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    rel: &str,
) -> Option<String> {
    let tuples = ctx
        .auth
        .store()
        .all_tuples_for_resource_rel(ctx.ns, entity, id, rel);
    for t in &tuples {
        if !t.is_active(ctx.now) {
            continue;
        }
        match &t.subject {
            Subject::Direct { kind, id: sid }
                if kind == &ctx.actor.kind && sid == &ctx.actor.id =>
            {
                return Some(format!("{entity}:{id}#{rel}@{}", ctx.actor));
            }
            Subject::Wildcard { kind } if kind == &ctx.actor.kind => {
                return Some(format!("{entity}:{id}#{rel}@{kind}:*"));
            }
            Subject::SubjectSet {
                kind,
                id: sid,
                relation,
            } if ctx
                .reachable
                .contains(&(kind.clone(), sid.clone(), relation.clone())) =>
            {
                return Some(format!("{entity}:{id}#{rel}@{kind}:{sid}#{relation}"));
            }
            _ => {}
        }
    }
    None
}

fn find_expired_witness<S: AccessStore + ?Sized>(
    ctx: &TraceCtx<'_, S>,
    entity: &str,
    id: &str,
    rel: &str,
    visited: &mut HashSet<(String, String, String)>,
) -> Option<String> {
    if !visited.insert((entity.to_string(), id.to_string(), rel.to_string())) {
        return None;
    }
    let tuples = ctx
        .auth
        .store()
        .all_tuples_for_resource_rel(ctx.ns, entity, id, rel);
    for t in &tuples {
        if let Some(exp) = t.expires_at
            && exp <= ctx.now
        {
            let matches_actor = match &t.subject {
                Subject::Direct { kind, id: sid } => {
                    kind == &ctx.actor.kind && sid == &ctx.actor.id
                }
                Subject::Wildcard { kind } => kind == &ctx.actor.kind,
                Subject::SubjectSet {
                    kind,
                    id: sid,
                    relation,
                } => ctx
                    .reachable
                    .contains(&(kind.clone(), sid.clone(), relation.clone())),
            };
            if matches_actor {
                let ago = format_elapsed_secs(ctx.now.saturating_sub(exp));
                return Some(format!(
                    "expired {ago} ago: {entity}:{id}#{rel}@{}",
                    t.subject
                ));
            }
        }
        if t.is_active(ctx.now)
            && let Subject::SubjectSet {
                kind,
                id: sid,
                relation,
            } = &t.subject
            && let Some(nested) = find_expired_witness(ctx, kind, sid, relation, visited)
        {
            return Some(nested);
        }
    }
    None
}
