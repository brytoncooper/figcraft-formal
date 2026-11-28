//! Declarative zero-dependency Rust DSL (`access_schema!`) and schema compiler.
//!
//! Compiles concise `actor`, `resource`, `fk`, `inherit`, `roles`, and `can` declarations
//! into a validated [`AccessModel`], resolving arrow targets (`parent->view`, `every(parent)->view`)
//! and intra-entity permission references automatically.

use std::collections::{HashMap, HashSet};

use crate::model::{
    AccessModel, ArrowTarget, ColumnRelation, CompileError, Expr, PermissionDef, RelTarget,
    RelationDef,
};

/// Unresolved expression produced by the `access_schema!` DSL before compilation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawExpr {
    Ref(String),
    AnyOf(Vec<RawExpr>),
    AllOf(Vec<RawExpr>),
    Exclude {
        include: Box<RawExpr>,
        exclude: Box<RawExpr>,
    },
    Through {
        relation: String,
        permission: String,
    },
    ThroughAll {
        relation: String,
        permission: String,
    },
}

/// Inheritance rule declared on a resource (`inherit parent => all;` or `inherit parent => [manage];`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InheritSpec {
    All {
        relation: String,
    },
    List {
        relation: String,
        permissions: Vec<String>,
    },
}

/// Unresolved resource specification built by [`SchemaBuilder`] or `access_schema!`.
#[derive(Clone, Debug, Default)]
pub struct ResourceSpec {
    pub name: String,
    pub fks: Vec<(String, String)>,
    pub inherits: Vec<InheritSpec>,
    pub roles: Vec<(String, Vec<RelTarget>, bool)>,
    pub permissions: Vec<(String, RawExpr)>,
}

/// Builder backing the `access_schema!` macro (and usable directly in Rust code).
#[derive(Clone, Debug, Default)]
pub struct SchemaBuilder {
    actors: Vec<String>,
    resources: Vec<ResourceSpec>,
}

impl SchemaBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn actor(&mut self, name: impl Into<String>) -> &mut Self {
        self.actors.push(name.into());
        self
    }

    pub fn resource(&mut self, spec: ResourceSpec) -> &mut Self {
        self.resources.push(spec);
        self
    }

    /// Validate and lower all declarations into a compiled [`AccessModel`].
    pub fn compile(self) -> Result<AccessModel, CompileError> {
        let mut seen_entities = HashSet::new();
        for a in &self.actors {
            if !seen_entities.insert(a.clone()) {
                return Err(CompileError::DuplicateEntity(a.clone()));
            }
        }
        let mut entities = Vec::with_capacity(self.resources.len());
        for res in &self.resources {
            if !seen_entities.insert(res.name.clone()) {
                return Err(CompileError::DuplicateEntity(res.name.clone()));
            }
            entities.push(res.name.clone());
        }

        let (relations, column_relations, rel_map) = collect_relations(&self.resources)?;
        let raw_perms = collect_raw_permissions(&self.resources, &rel_map)?;
        let perms_by_entity = index_permission_names(&raw_perms);
        let permissions = lower_all_permissions(&raw_perms, &rel_map, &perms_by_entity)?;

        Ok(AccessModel::from_parts(
            self.actors,
            entities,
            relations,
            permissions,
            column_relations,
        ))
    }
}

type RelTargetMap = HashMap<(String, String), Vec<RelTarget>>;

fn collect_relations(
    resources: &[ResourceSpec],
) -> Result<(Vec<RelationDef>, Vec<ColumnRelation>, RelTargetMap), CompileError> {
    let mut relations: Vec<RelationDef> = Vec::new();
    let mut columns = Vec::new();
    let mut rel_map: RelTargetMap = HashMap::new();

    for res in resources {
        let mut local_rel_indices: HashMap<String, usize> = HashMap::new();
        for (rel_name, target_entity) in &res.fks {
            columns.push(ColumnRelation::new(&res.name, rel_name, target_entity));
            let target = RelTarget::entity(target_entity);
            if let Some(&idx) = local_rel_indices.get(rel_name) {
                if let Some(existing) = relations.get_mut(idx)
                    && !existing.targets.contains(&target)
                {
                    existing.targets.push(target);
                }
            } else {
                let idx = relations.len();
                local_rel_indices.insert(rel_name.clone(), idx);
                relations.push(RelationDef::new(&res.name, rel_name, vec![target]));
            }
        }
        for (role_name, targets, expirable) in &res.roles {
            if let Some(&idx) = local_rel_indices.get(role_name) {
                if let Some(existing) = relations.get_mut(idx) {
                    for t in targets {
                        if !existing.targets.contains(t) {
                            existing.targets.push(t.clone());
                        }
                    }
                    existing.expirable |= *expirable;
                }
            } else {
                let idx = relations.len();
                local_rel_indices.insert(role_name.clone(), idx);
                let mut def = RelationDef::new(&res.name, role_name, targets.clone());
                if *expirable {
                    def = def.expirable();
                }
                relations.push(def);
            }
        }
    }

    let mut seen = HashSet::new();
    for r in &relations {
        let key = (r.entity.clone(), r.name.clone());
        if !seen.insert(key.clone()) {
            return Err(CompileError::DuplicateRelation {
                entity: r.entity.clone(),
                relation: r.name.clone(),
            });
        }
        rel_map.insert(key, r.targets.clone());
    }
    Ok((relations, columns, rel_map))
}

fn collect_raw_permissions(
    resources: &[ResourceSpec],
    rel_map: &RelTargetMap,
) -> Result<Vec<(String, String, RawExpr)>, CompileError> {
    let mut declared_by_entity: HashMap<String, Vec<String>> = HashMap::new();
    for res in resources {
        let mut names = Vec::new();
        for (pname, _) in &res.permissions {
            if names.contains(pname) {
                return Err(CompileError::DuplicatePermission {
                    entity: res.name.clone(),
                    permission: pname.clone(),
                });
            }
            names.push(pname.clone());
        }
        declared_by_entity.insert(res.name.clone(), names);
    }

    let mut out = Vec::new();
    for res in resources {
        let mut merged: Vec<(String, RawExpr)> = Vec::new();
        for inh in &res.inherits {
            apply_inheritance(res, inh, rel_map, &declared_by_entity, &mut merged)?;
        }
        for (pname, expr) in &res.permissions {
            if let Some((_, existing)) = merged.iter_mut().find(|(n, _)| n == pname) {
                let combined = RawExpr::AnyOf(vec![existing.clone(), expr.clone()]);
                *existing = combined;
            } else {
                merged.push((pname.clone(), expr.clone()));
            }
        }
        for (pname, expr) in merged {
            out.push((res.name.clone(), pname, expr));
        }
    }
    Ok(out)
}

fn apply_inheritance(
    res: &ResourceSpec,
    inh: &InheritSpec,
    rel_map: &RelTargetMap,
    declared_by_entity: &HashMap<String, Vec<String>>,
    merged: &mut Vec<(String, RawExpr)>,
) -> Result<(), CompileError> {
    let (relation, requested) = match inh {
        InheritSpec::All { relation } => (relation, None),
        InheritSpec::List {
            relation,
            permissions,
        } => (relation, Some(permissions.as_slice())),
    };
    let Some(targets) = rel_map.get(&(res.name.clone(), relation.clone())) else {
        return Err(CompileError::UnknownRelation {
            entity: res.name.clone(),
            permission: "<inherit>".to_string(),
            relation: relation.clone(),
        });
    };
    let parent_entities: Vec<&str> = targets
        .iter()
        .filter_map(|t| match t {
            RelTarget::Entity(e) => Some(e.as_str()),
            _ => None,
        })
        .collect();
    if parent_entities.is_empty() {
        return Err(CompileError::NoEntityTargetsForArrow {
            entity: res.name.clone(),
            permission: "<inherit>".to_string(),
            relation: relation.clone(),
        });
    }
    let to_inherit: Vec<String> = match requested {
        Some(list) => {
            for p in list {
                let exists = parent_entities.iter().any(|pe| {
                    declared_by_entity
                        .get(*pe)
                        .is_some_and(|ps| ps.iter().any(|x| x == p))
                });
                if !exists {
                    return Err(CompileError::MissingInheritedPermission {
                        entity: res.name.clone(),
                        relation: relation.clone(),
                        permission: p.clone(),
                    });
                }
            }
            list.to_vec()
        }
        None => {
            let mut all = Vec::new();
            for pe in &parent_entities {
                if let Some(ps) = declared_by_entity.get(*pe) {
                    for p in ps {
                        if !all.contains(p) {
                            all.push(p.clone());
                        }
                    }
                }
            }
            all
        }
    };
    for pname in to_inherit {
        let arrow = RawExpr::Through {
            relation: relation.clone(),
            permission: pname.clone(),
        };
        if let Some((_, existing)) = merged.iter_mut().find(|(n, _)| n == &pname) {
            *existing = RawExpr::AnyOf(vec![existing.clone(), arrow]);
        } else {
            merged.push((pname, arrow));
        }
    }
    Ok(())
}

fn index_permission_names(
    raw_perms: &[(String, String, RawExpr)],
) -> HashMap<String, HashMap<String, RawExpr>> {
    let mut map: HashMap<String, HashMap<String, RawExpr>> = HashMap::new();
    for (e, p, expr) in raw_perms {
        map.entry(e.clone())
            .or_default()
            .insert(p.clone(), expr.clone());
    }
    map
}

fn lower_all_permissions(
    raw_perms: &[(String, String, RawExpr)],
    rel_map: &RelTargetMap,
    perms_by_entity: &HashMap<String, HashMap<String, RawExpr>>,
) -> Result<Vec<PermissionDef>, CompileError> {
    let mut out = Vec::with_capacity(raw_perms.len());
    for (entity, perm, expr) in raw_perms {
        let mut expanding = HashSet::new();
        expanding.insert(perm.clone());
        let lowered = lower_expr(entity, perm, expr, rel_map, perms_by_entity, &mut expanding)?;
        out.push(PermissionDef::new(entity, perm, lowered));
    }
    Ok(out)
}

fn lower_expr_list(
    entity: &str,
    perm: &str,
    items: &[RawExpr],
    rel_map: &RelTargetMap,
    perms_by_entity: &HashMap<String, HashMap<String, RawExpr>>,
    expanding: &mut HashSet<String>,
) -> Result<Vec<Expr>, CompileError> {
    items
        .iter()
        .map(|c| lower_expr(entity, perm, c, rel_map, perms_by_entity, expanding))
        .collect()
}

fn lower_expr(
    entity: &str,
    perm: &str,
    raw: &RawExpr,
    rel_map: &RelTargetMap,
    perms_by_entity: &HashMap<String, HashMap<String, RawExpr>>,
    expanding: &mut HashSet<String>,
) -> Result<Expr, CompileError> {
    match raw {
        RawExpr::Ref(name) => {
            if rel_map.contains_key(&(entity.to_string(), name.clone())) {
                return Ok(Expr::Rel(name.clone()));
            }
            if let Some(target_raw) = perms_by_entity.get(entity).and_then(|m| m.get(name)) {
                if !expanding.insert(name.clone()) {
                    return Err(CompileError::SelfReferentialPermission {
                        entity: entity.to_string(),
                        permission: name.clone(),
                    });
                }
                let res = lower_expr(
                    entity,
                    perm,
                    target_raw,
                    rel_map,
                    perms_by_entity,
                    expanding,
                )?;
                expanding.remove(name);
                return Ok(res);
            }
            Err(CompileError::UnknownRelation {
                entity: entity.to_string(),
                permission: perm.to_string(),
                relation: name.clone(),
            })
        }
        RawExpr::AnyOf(cs) => Ok(Expr::AnyOf(lower_expr_list(
            entity,
            perm,
            cs,
            rel_map,
            perms_by_entity,
            expanding,
        )?)),
        RawExpr::AllOf(cs) => Ok(Expr::AllOf(lower_expr_list(
            entity,
            perm,
            cs,
            rel_map,
            perms_by_entity,
            expanding,
        )?)),
        RawExpr::Exclude { include, exclude } => Ok(Expr::Exclude {
            include: Box::new(lower_expr(
                entity,
                perm,
                include,
                rel_map,
                perms_by_entity,
                expanding,
            )?),
            exclude: Box::new(lower_expr(
                entity,
                perm,
                exclude,
                rel_map,
                perms_by_entity,
                expanding,
            )?),
        }),
        RawExpr::Through {
            relation,
            permission,
        } => {
            let targets = resolve_arrow_targets(
                entity,
                perm,
                relation,
                permission,
                rel_map,
                perms_by_entity,
            )?;
            Ok(Expr::Through {
                relation: relation.clone(),
                targets,
            })
        }
        RawExpr::ThroughAll {
            relation,
            permission,
        } => {
            let targets = resolve_arrow_targets(
                entity,
                perm,
                relation,
                permission,
                rel_map,
                perms_by_entity,
            )?;
            Ok(Expr::ThroughAll {
                relation: relation.clone(),
                targets,
            })
        }
    }
}

fn resolve_arrow_targets(
    entity: &str,
    perm: &str,
    relation: &str,
    target_perm: &str,
    rel_map: &RelTargetMap,
    perms_by_entity: &HashMap<String, HashMap<String, RawExpr>>,
) -> Result<Vec<ArrowTarget>, CompileError> {
    let Some(rel_targets) = rel_map.get(&(entity.to_string(), relation.to_string())) else {
        return Err(CompileError::UnknownRelation {
            entity: entity.to_string(),
            permission: perm.to_string(),
            relation: relation.to_string(),
        });
    };
    let entity_targets: Vec<&str> = rel_targets
        .iter()
        .filter_map(|t| match t {
            RelTarget::Entity(e) => Some(e.as_str()),
            _ => None,
        })
        .collect();
    if entity_targets.is_empty() {
        return Err(CompileError::NoEntityTargetsForArrow {
            entity: entity.to_string(),
            permission: perm.to_string(),
            relation: relation.to_string(),
        });
    }
    let mut resolved = Vec::new();
    for te in &entity_targets {
        let has_perm = perms_by_entity
            .get(*te)
            .is_some_and(|m| m.contains_key(target_perm));
        if has_perm {
            resolved.push(ArrowTarget::new(*te, target_perm));
        }
    }
    if resolved.is_empty() {
        let first = entity_targets.first().copied().unwrap_or("?");
        return Err(CompileError::UnknownArrowTargetPermission {
            entity: entity.to_string(),
            permission: perm.to_string(),
            relation: relation.to_string(),
            target_entity: first.to_string(),
            target_permission: target_perm.to_string(),
        });
    }
    Ok(resolved)
}

/// Declarative zero-dependency DSL for defining ReBAC authorization schemas.
///
/// Supports:
/// - `actor <name>;`
/// - `resource <name> { fk ...; inherit ...; roles { ... } can { ... } }`
/// - Role targets: `user`, `user:*` (wildcard), `team::member` (userset), `[expiring]` flag
/// - Permission expressions: `a | b` (union), `a & b` (intersection), `a - b` (exclusion / `.unless`),
///   `rel->perm` (`through`), `every(rel)->perm` (`throughAll`), and `( ... )` grouping.
#[macro_export]
macro_rules! access_schema {
    ($($item:tt)*) => {{
        let mut __builder = $crate::dsl::SchemaBuilder::new();
        $crate::__access_schema_items!(__builder; $($item)*);
        __builder.compile()
    }};
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_schema_items {
    ($b:ident;) => {};
    ($b:ident; actor $name:ident; $($rest:tt)*) => {
        $b.actor(stringify!($name));
        $crate::__access_schema_items!($b; $($rest)*);
    };
    ($b:ident; resource $name:ident { $($body:tt)* } $($rest:tt)*) => {
        {
            let mut __res = $crate::dsl::ResourceSpec {
                name: stringify!($name).to_string(),
                ..$crate::dsl::ResourceSpec::default()
            };
            $crate::__access_resource_body!(__res; $($body)*);
            $b.resource(__res);
        }
        $crate::__access_schema_items!($b; $($rest)*);
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_resource_body {
    ($r:ident;) => {};
    ($r:ident; fk $rel:ident -> $target:ident; $($rest:tt)*) => {
        $r.fks.push((stringify!($rel).to_string(), stringify!($target).to_string()));
        $crate::__access_resource_body!($r; $($rest)*);
    };
    ($r:ident; inherit $rel:ident => all; $($rest:tt)*) => {
        $r.inherits.push($crate::dsl::InheritSpec::All {
            relation: stringify!($rel).to_string(),
        });
        $crate::__access_resource_body!($r; $($rest)*);
    };
    ($r:ident; inherit $rel:ident => [$($perm:ident),* $(,)?]; $($rest:tt)*) => {
        $r.inherits.push($crate::dsl::InheritSpec::List {
            relation: stringify!($rel).to_string(),
            permissions: vec![$(stringify!($perm).to_string()),*],
        });
        $crate::__access_resource_body!($r; $($rest)*);
    };
    ($r:ident; roles { $($roles:tt)* } $($rest:tt)*) => {
        $crate::__access_roles!($r; $($roles)*);
        $crate::__access_resource_body!($r; $($rest)*);
    };
    ($r:ident; can { $($perms:tt)* } $($rest:tt)*) => {
        $crate::__access_perms!($r; $($perms)*);
        $crate::__access_resource_body!($r; $($rest)*);
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_roles {
    ($r:ident;) => {};
    ($r:ident; $name:ident : $($rest:tt)+) => {
        {
            let mut __targets = Vec::new();
            let mut __expirable = false;
            $crate::__access_role_targets!($r; $name; __targets; __expirable; $($rest)+);
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_role_targets {
    ($r:ident; $name:ident; $ts:ident; $exp:ident; [expiring] , $($rest:tt)*) => {
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; [expiring]) => {
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident : * | $($rest:tt)+) => {
        $ts.push($crate::RelTarget::wildcard(stringify!($ent)));
        $crate::__access_role_targets!($r; $name; $ts; $exp; $($rest)+);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident : * [expiring] , $($rest:tt)*) => {
        $ts.push($crate::RelTarget::wildcard(stringify!($ent)));
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident : * [expiring]) => {
        $ts.push($crate::RelTarget::wildcard(stringify!($ent)));
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident : * , $($rest:tt)*) => {
        $ts.push($crate::RelTarget::wildcard(stringify!($ent)));
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident : *) => {
        $ts.push($crate::RelTarget::wildcard(stringify!($ent)));
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident :: $rel:ident | $($rest:tt)+) => {
        $ts.push($crate::RelTarget::subject_set(stringify!($ent), stringify!($rel)));
        $crate::__access_role_targets!($r; $name; $ts; $exp; $($rest)+);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident :: $rel:ident [expiring] , $($rest:tt)*) => {
        $ts.push($crate::RelTarget::subject_set(stringify!($ent), stringify!($rel)));
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident :: $rel:ident [expiring]) => {
        $ts.push($crate::RelTarget::subject_set(stringify!($ent), stringify!($rel)));
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident :: $rel:ident , $($rest:tt)*) => {
        $ts.push($crate::RelTarget::subject_set(stringify!($ent), stringify!($rel)));
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident :: $rel:ident) => {
        $ts.push($crate::RelTarget::subject_set(stringify!($ent), stringify!($rel)));
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident | $($rest:tt)+) => {
        $ts.push($crate::RelTarget::entity(stringify!($ent)));
        $crate::__access_role_targets!($r; $name; $ts; $exp; $($rest)+);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident [expiring] , $($rest:tt)*) => {
        $ts.push($crate::RelTarget::entity(stringify!($ent)));
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident [expiring]) => {
        $ts.push($crate::RelTarget::entity(stringify!($ent)));
        $exp = true;
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident , $($rest:tt)*) => {
        $ts.push($crate::RelTarget::entity(stringify!($ent)));
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
        $crate::__access_roles!($r; $($rest)*);
    };
    ($r:ident; $name:ident; $ts:ident; $exp:ident; $ent:ident) => {
        $ts.push($crate::RelTarget::entity(stringify!($ent)));
        $r.roles.push((stringify!($name).to_string(), $ts, $exp));
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_perms {
    ($r:ident;) => {};
    ($r:ident; $name:ident = $($rest:tt)+) => {
        $crate::__access_perm_split!($r; $name; []; $($rest)+);
    };
}

/// Split permission expressions at top-level `,` boundaries.
#[doc(hidden)]
#[macro_export]
macro_rules! __access_perm_split {
    ($r:ident; $name:ident; [$($acc:tt)+]; , $($rest:tt)*) => {
        $r.permissions.push((
            stringify!($name).to_string(),
            $crate::__access_expr!($($acc)+),
        ));
        $crate::__access_perms!($r; $($rest)*);
    };
    ($r:ident; $name:ident; [$($acc:tt)*]; $head:tt $($tail:tt)+) => {
        $crate::__access_perm_split!($r; $name; [$($acc)* $head]; $($tail)+);
    };
    ($r:ident; $name:ident; [$($acc:tt)*]; $last:tt) => {
        $r.permissions.push((
            stringify!($name).to_string(),
            $crate::__access_expr!($($acc)* $last),
        ));
    };
}

/// Parse an expression with precedence: `-` (lowest, left-assoc), `|`, `&`, atoms.
#[doc(hidden)]
#[macro_export]
macro_rules! __access_expr {
    ($($tokens:tt)+) => {
        $crate::__access_parse_exclude!([] ; $($tokens)+)
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_parse_exclude {
    ([$($left:tt)+] ; - $($right:tt)+) => {
        $crate::dsl::RawExpr::Exclude {
            include: Box::new($crate::__access_parse_or!([] ; $($left)+)),
            exclude: Box::new($crate::__access_parse_or!([] ; $($right)+)),
        }
    };
    ([$($left:tt)*] ; $head:tt $($tail:tt)+) => {
        $crate::__access_parse_exclude!([$($left)* $head] ; $($tail)+)
    };
    ([$($left:tt)*] ; $last:tt) => {
        $crate::__access_parse_or!([] ; $($left)* $last)
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_parse_or {
    ([$($acc:tt)*] ; $($tokens:tt)+) => {
        $crate::__access_collect_or!([] ; [] ; $($tokens)+)
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_collect_or {
    ([$($arms:expr),*] ; [$($cur:tt)+] ; | $($rest:tt)+) => {
        $crate::__access_collect_or!(
            [$($arms,)* $crate::__access_parse_and!([] ; $($cur)+)] ; [] ; $($rest)+
        )
    };
    ([$($arms:expr),*] ; [$($cur:tt)*] ; $head:tt $($tail:tt)+) => {
        $crate::__access_collect_or!([$($arms),*] ; [$($cur)* $head] ; $($tail)+)
    };
    ([] ; [$($cur:tt)*] ; $last:tt) => {
        $crate::__access_parse_and!([] ; $($cur)* $last)
    };
    ([$($arms:expr),+] ; [$($cur:tt)*] ; $last:tt) => {
        $crate::dsl::RawExpr::AnyOf(vec![$($arms,)+ $crate::__access_parse_and!([] ; $($cur)* $last)])
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_parse_and {
    ([$($acc:tt)*] ; $($tokens:tt)+) => {
        $crate::__access_collect_and!([] ; [] ; $($tokens)+)
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_collect_and {
    ([$($arms:expr),*] ; [$($cur:tt)+] ; & $($rest:tt)+) => {
        $crate::__access_collect_and!(
            [$($arms,)* $crate::__access_atom!($($cur)+)] ; [] ; $($rest)+
        )
    };
    ([$($arms:expr),*] ; [$($cur:tt)*] ; $head:tt $($tail:tt)+) => {
        $crate::__access_collect_and!([$($arms),*] ; [$($cur)* $head] ; $($tail)+)
    };
    ([] ; [$($cur:tt)*] ; $last:tt) => {
        $crate::__access_atom!($($cur)* $last)
    };
    ([$($arms:expr),+] ; [$($cur:tt)*] ; $last:tt) => {
        $crate::dsl::RawExpr::AllOf(vec![$($arms,)+ $crate::__access_atom!($($cur)* $last)])
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __access_atom {
    (( $($inner:tt)+ )) => {
        $crate::__access_expr!($($inner)+)
    };
    (every($rel:ident) -> $perm:ident) => {
        $crate::dsl::RawExpr::ThroughAll {
            relation: stringify!($rel).to_string(),
            permission: stringify!($perm).to_string(),
        }
    };
    ($rel:ident -> $perm:ident) => {
        $crate::dsl::RawExpr::Through {
            relation: stringify!($rel).to_string(),
            permission: stringify!($perm).to_string(),
        }
    };
    ($name:ident) => {
        $crate::dsl::RawExpr::Ref(stringify!($name).to_string())
    };
}
