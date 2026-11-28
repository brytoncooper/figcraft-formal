//! Authorization schema IR, tuples, direct-column relations, and validation.

use std::collections::HashMap;
use std::fmt;

/// Concrete actor requesting access (e.g. `Actor::new("user", "ada")` or `Actor::new("link", "tok-1")`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Actor {
    pub kind: String,
    pub id: String,
}

impl Actor {
    pub fn new(kind: impl Into<String>, id: impl Into<String>) -> Self {
        Self {
            kind: kind.into(),
            id: id.into(),
        }
    }
}

impl fmt::Display for Actor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.kind, self.id)
    }
}

/// Subject stored in a relationship tuple.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Subject {
    Direct {
        kind: String,
        id: String,
    },
    Wildcard {
        kind: String,
    },
    SubjectSet {
        kind: String,
        id: String,
        relation: String,
    },
}

impl Subject {
    pub fn direct(kind: impl Into<String>, id: impl Into<String>) -> Self {
        Self::Direct {
            kind: kind.into(),
            id: id.into(),
        }
    }

    pub fn wildcard(kind: impl Into<String>) -> Self {
        Self::Wildcard { kind: kind.into() }
    }

    pub fn subject_set(
        kind: impl Into<String>,
        id: impl Into<String>,
        relation: impl Into<String>,
    ) -> Self {
        Self::SubjectSet {
            kind: kind.into(),
            id: id.into(),
            relation: relation.into(),
        }
    }

    /// True if this subject matches the declared relation target.
    pub fn matches_target(&self, target: &RelTarget) -> bool {
        match (self, target) {
            (Self::Direct { kind, .. }, RelTarget::Entity(tk)) => kind == tk,
            (Self::Wildcard { kind }, RelTarget::Wildcard(tk)) => kind == tk,
            (
                Self::SubjectSet { kind, relation, .. },
                RelTarget::SubjectSet {
                    entity,
                    relation: tr,
                },
            ) => kind == entity && relation == tr,
            _ => false,
        }
    }
}

impl fmt::Display for Subject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Direct { kind, id } => write!(f, "{kind}:{id}"),
            Self::Wildcard { kind } => write!(f, "{kind}:*"),
            Self::SubjectSet { kind, id, relation } => write!(f, "{kind}:{id}#{relation}"),
        }
    }
}

/// One relationship tuple in a namespace (`expires_at <= now` is strictly inactive).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Tuple {
    pub namespace: String,
    pub resource_kind: String,
    pub resource_id: String,
    pub relation: String,
    pub subject: Subject,
    pub expires_at: Option<u64>,
}

impl Tuple {
    pub fn new(
        namespace: impl Into<String>,
        resource_kind: impl Into<String>,
        resource_id: impl Into<String>,
        relation: impl Into<String>,
        subject: Subject,
    ) -> Self {
        Self {
            namespace: namespace.into(),
            resource_kind: resource_kind.into(),
            resource_id: resource_id.into(),
            relation: relation.into(),
            subject,
            expires_at: None,
        }
    }

    pub fn with_expiry(mut self, expires_at: u64) -> Self {
        self.expires_at = Some(expires_at);
        self
    }

    /// Exact expiration cutoff matching `DadsAccess.Semantics.tupleActive`:
    /// active iff `expires_at` is `None` or strictly greater than `now`.
    pub fn is_active(&self, now: u64) -> bool {
        self.expires_at.is_none_or(|exp| now < exp)
    }
}

/// Declared target shape on a relation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RelTarget {
    Entity(String),
    Wildcard(String),
    SubjectSet { entity: String, relation: String },
}

impl RelTarget {
    pub fn entity(kind: impl Into<String>) -> Self {
        Self::Entity(kind.into())
    }

    pub fn wildcard(kind: impl Into<String>) -> Self {
        Self::Wildcard(kind.into())
    }

    pub fn subject_set(entity: impl Into<String>, relation: impl Into<String>) -> Self {
        Self::SubjectSet {
            entity: entity.into(),
            relation: relation.into(),
        }
    }
}

/// Declared relation on an entity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationDef {
    pub entity: String,
    pub name: String,
    pub targets: Vec<RelTarget>,
    pub expirable: bool,
}

impl RelationDef {
    pub fn new(
        entity: impl Into<String>,
        name: impl Into<String>,
        targets: Vec<RelTarget>,
    ) -> Self {
        Self {
            entity: entity.into(),
            name: name.into(),
            targets,
            expirable: false,
        }
    }

    pub fn expirable(mut self) -> Self {
        self.expirable = true;
        self
    }
}

/// Single-target foreign-key relation backed directly by an application table column
/// (e.g. `file.project -> project`, `project.team -> team`) without duplicating rows into tuples.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ColumnRelation {
    pub entity: String,
    pub relation: String,
    pub target_entity: String,
}

impl ColumnRelation {
    pub fn new(
        entity: impl Into<String>,
        relation: impl Into<String>,
        target_entity: impl Into<String>,
    ) -> Self {
        Self {
            entity: entity.into(),
            relation: relation.into(),
            target_entity: target_entity.into(),
        }
    }
}

/// Arrow target resolved at compile time (`entity#permission`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ArrowTarget {
    pub entity: String,
    pub permission: String,
}

impl ArrowTarget {
    pub fn new(entity: impl Into<String>, permission: impl Into<String>) -> Self {
        Self {
            entity: entity.into(),
            permission: permission.into(),
        }
    }
}

/// Permission expression AST mirroring `DadsAccess.Model.Expr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Rel(String),
    AnyOf(Vec<Expr>),
    AllOf(Vec<Expr>),
    Exclude {
        include: Box<Expr>,
        exclude: Box<Expr>,
    },
    Through {
        relation: String,
        targets: Vec<ArrowTarget>,
    },
    ThroughAll {
        relation: String,
        targets: Vec<ArrowTarget>,
    },
}

impl Expr {
    pub fn rel(name: impl Into<String>) -> Self {
        Self::Rel(name.into())
    }

    pub fn any_of(children: Vec<Expr>) -> Self {
        Self::AnyOf(children)
    }

    pub fn all_of(children: Vec<Expr>) -> Self {
        Self::AllOf(children)
    }

    pub fn through(relation: impl Into<String>, targets: Vec<ArrowTarget>) -> Self {
        Self::Through {
            relation: relation.into(),
            targets,
        }
    }

    pub fn through_all(relation: impl Into<String>, targets: Vec<ArrowTarget>) -> Self {
        Self::ThroughAll {
            relation: relation.into(),
            targets,
        }
    }

    /// Explicit exclusion (`.unless(banned)`): grants access only when `self` holds and `exclude` does not.
    pub fn unless(self, exclude: Expr) -> Self {
        Self::Exclude {
            include: Box::new(self),
            exclude: Box::new(exclude),
        }
    }

    /// Human-readable expression text matching `.zed` / tree notation.
    pub fn describe(&self) -> String {
        match self {
            Self::Rel(r) => r.clone(),
            Self::AnyOf(cs) => cs
                .iter()
                .map(|c| match c {
                    Self::Exclude { .. } => format!("({})", c.describe()),
                    _ => c.describe(),
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::AllOf(cs) => format!(
                "({})",
                cs.iter()
                    .map(Self::describe)
                    .collect::<Vec<_>>()
                    .join(" & ")
            ),
            Self::Exclude { include, exclude } => {
                format!("({}) - ({})", include.describe(), exclude.describe())
            }
            Self::Through { relation, targets } => {
                let perm = targets.first().map_or("?", |t| t.permission.as_str());
                format!("{relation}->{perm}")
            }
            Self::ThroughAll { relation, targets } => {
                let perm = targets.first().map_or("?", |t| t.permission.as_str());
                format!("{relation}.all({perm})")
            }
        }
    }
}

/// Declared permission on an entity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermissionDef {
    pub entity: String,
    pub name: String,
    pub expr: Expr,
}

impl PermissionDef {
    pub fn new(entity: impl Into<String>, name: impl Into<String>, expr: Expr) -> Self {
        Self {
            entity: entity.into(),
            name: name.into(),
            expr,
        }
    }
}

/// Error returned when writing a tuple that violates the compiled schema.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValidationError {
    UndeclaredRelation {
        entity: String,
        relation: String,
    },
    InvalidSubjectTarget {
        entity: String,
        relation: String,
        subject: Subject,
    },
}

impl fmt::Display for ValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UndeclaredRelation { entity, relation } => {
                write!(f, "undeclared relation {entity}#{relation}")
            }
            Self::InvalidSubjectTarget {
                entity,
                relation,
                subject,
            } => {
                write!(
                    f,
                    "subject {subject} is not allowed for {entity}#{relation}"
                )
            }
        }
    }
}

impl std::error::Error for ValidationError {}

/// Error returned when compiling a schema via the declarative DSL.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileError {
    DuplicateEntity(String),
    DuplicateRelation {
        entity: String,
        relation: String,
    },
    DuplicatePermission {
        entity: String,
        permission: String,
    },
    UnknownRelation {
        entity: String,
        permission: String,
        relation: String,
    },
    UnknownArrowTargetPermission {
        entity: String,
        permission: String,
        relation: String,
        target_entity: String,
        target_permission: String,
    },
    NoEntityTargetsForArrow {
        entity: String,
        permission: String,
        relation: String,
    },
    MissingInheritedPermission {
        entity: String,
        relation: String,
        permission: String,
    },
    SelfReferentialPermission {
        entity: String,
        permission: String,
    },
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateEntity(e) => write!(f, "duplicate entity `{e}`"),
            Self::DuplicateRelation { entity, relation } => {
                write!(f, "duplicate relation `{entity}#{relation}`")
            }
            Self::DuplicatePermission { entity, permission } => {
                write!(f, "duplicate permission `{entity}#{permission}`")
            }
            Self::UnknownRelation {
                entity,
                permission,
                relation,
            } => write!(
                f,
                "permission `{entity}#{permission}` references unknown relation or permission `{relation}`"
            ),
            Self::UnknownArrowTargetPermission {
                entity,
                permission,
                relation,
                target_entity,
                target_permission,
            } => write!(
                f,
                "permission `{entity}#{permission}` traverses `{relation}->{target_permission}`, but `{target_entity}` has no permission `{target_permission}`"
            ),
            Self::NoEntityTargetsForArrow {
                entity,
                permission,
                relation,
            } => write!(
                f,
                "permission `{entity}#{permission}` traverses `{relation}`, which has no direct entity targets"
            ),
            Self::MissingInheritedPermission {
                entity,
                relation,
                permission,
            } => write!(
                f,
                "entity `{entity}` inherits `{permission}` via `{relation}`, but parent does not declare `{permission}`"
            ),
            Self::SelfReferentialPermission { entity, permission } => {
                write!(
                    f,
                    "permission `{entity}#{permission}` directly references itself without traversing a relation"
                )
            }
        }
    }
}

impl std::error::Error for CompileError {}

/// Compiled authorization schema with O(1) relation/permission lookups and cycle detection.
#[derive(Clone, Debug)]
pub struct AccessModel {
    pub actors: Vec<String>,
    pub entities: Vec<String>,
    pub relations: Vec<RelationDef>,
    pub permissions: Vec<PermissionDef>,
    pub column_relations: Vec<ColumnRelation>,
    rel_index: HashMap<(String, String), usize>,
    perm_index: HashMap<(String, String), usize>,
    has_perm_cycles: bool,
}

impl AccessModel {
    pub fn compile(relations: Vec<RelationDef>, permissions: Vec<PermissionDef>) -> Self {
        Self::compile_with_columns(relations, permissions, Vec::new())
    }

    pub fn compile_with_columns(
        relations: Vec<RelationDef>,
        permissions: Vec<PermissionDef>,
        column_relations: Vec<ColumnRelation>,
    ) -> Self {
        let mut entities = Vec::new();
        for r in &relations {
            if !entities.contains(&r.entity) {
                entities.push(r.entity.clone());
            }
        }
        for p in &permissions {
            if !entities.contains(&p.entity) {
                entities.push(p.entity.clone());
            }
        }
        Self::from_parts(
            Vec::new(),
            entities,
            relations,
            permissions,
            column_relations,
        )
    }

    pub(crate) fn from_parts(
        actors: Vec<String>,
        entities: Vec<String>,
        relations: Vec<RelationDef>,
        permissions: Vec<PermissionDef>,
        column_relations: Vec<ColumnRelation>,
    ) -> Self {
        let mut rel_index = HashMap::with_capacity(relations.len());
        for (i, r) in relations.iter().enumerate() {
            rel_index.insert((r.entity.clone(), r.name.clone()), i);
        }
        let mut perm_index = HashMap::with_capacity(permissions.len());
        for (i, p) in permissions.iter().enumerate() {
            perm_index.insert((p.entity.clone(), p.name.clone()), i);
        }
        let has_perm_cycles = detect_permission_cycles(&permissions);
        Self {
            actors,
            entities,
            relations,
            permissions,
            column_relations,
            rel_index,
            perm_index,
            has_perm_cycles,
        }
    }

    pub fn find_relation(&self, entity: &str, relation: &str) -> Option<&RelationDef> {
        let idx = *self
            .rel_index
            .get(&(entity.to_string(), relation.to_string()))?;
        self.relations.get(idx)
    }

    pub fn find_permission(&self, entity: &str, permission: &str) -> Option<&PermissionDef> {
        let idx = *self
            .perm_index
            .get(&(entity.to_string(), permission.to_string()))?;
        self.permissions.get(idx)
    }

    /// True if any permission arrow dependency forms a cycle (e.g. recursive folders).
    pub fn has_permission_cycles(&self) -> bool {
        self.has_perm_cycles
    }

    /// Validate that `tuple` conforms to a declared relation and target shape.
    pub fn validate_tuple(&self, tuple: &Tuple) -> Result<(), ValidationError> {
        let Some(rel) = self.find_relation(&tuple.resource_kind, &tuple.relation) else {
            return Err(ValidationError::UndeclaredRelation {
                entity: tuple.resource_kind.clone(),
                relation: tuple.relation.clone(),
            });
        };
        if rel.targets.iter().any(|t| tuple.subject.matches_target(t)) {
            Ok(())
        } else {
            Err(ValidationError::InvalidSubjectTarget {
                entity: tuple.resource_kind.clone(),
                relation: tuple.relation.clone(),
                subject: tuple.subject.clone(),
            })
        }
    }
}

fn collect_arrow_deps(expr: &Expr, out: &mut Vec<(String, String)>) {
    match expr {
        Expr::Rel(_) => {}
        Expr::AnyOf(cs) | Expr::AllOf(cs) => {
            for c in cs {
                collect_arrow_deps(c, out);
            }
        }
        Expr::Exclude { include, exclude } => {
            collect_arrow_deps(include, out);
            collect_arrow_deps(exclude, out);
        }
        Expr::Through { targets, .. } | Expr::ThroughAll { targets, .. } => {
            for t in targets {
                out.push((t.entity.clone(), t.permission.clone()));
            }
        }
    }
}

fn detect_permission_cycles(permissions: &[PermissionDef]) -> bool {
    let mut adj: HashMap<(&str, &str), Vec<(String, String)>> =
        HashMap::with_capacity(permissions.len());
    for p in permissions {
        let mut deps = Vec::new();
        collect_arrow_deps(&p.expr, &mut deps);
        adj.insert((p.entity.as_str(), p.name.as_str()), deps);
    }
    let mut color: HashMap<(&str, &str), u8> = HashMap::with_capacity(permissions.len());
    fn dfs<'a>(
        node: (&'a str, &'a str),
        adj: &'a HashMap<(&'a str, &'a str), Vec<(String, String)>>,
        color: &mut HashMap<(&'a str, &'a str), u8>,
    ) -> bool {
        color.insert(node, 1);
        if let Some(deps) = adj.get(&node) {
            for (de, dp) in deps {
                let next = (de.as_str(), dp.as_str());
                match color.get(&next).copied().unwrap_or(0) {
                    1 => return true,
                    0 if adj.contains_key(&next) && dfs(next, adj, color) => return true,
                    _ => {}
                }
            }
        }
        color.insert(node, 2);
        false
    }
    for p in permissions {
        let start = (p.entity.as_str(), p.name.as_str());
        if color.get(&start).copied().unwrap_or(0) == 0 && dfs(start, &adj, &mut color) {
            return true;
        }
    }
    false
}
