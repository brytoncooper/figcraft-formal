//! Concrete FigCraft authorization schema (`#742`, `#1866`).
//!
//! Unifies accounts, organizations, teams, projects, files, branches, libraries,
//! zero-account share links (with optional expiration), and explicit bans in one
//! small ReBAC graph while preserving admin-vs-content separation (#1866).

use crate::model::{
    AccessModel, ArrowTarget, ColumnRelation, Expr, PermissionDef, RelTarget, RelationDef,
};

/// Build the FigCraft authorization model covering:
/// - `org`: `admin`, `member` (`manage_org` does NOT automatically imply `file#view`!)
/// - `team`: `org` (FK), `admin`, `member`
/// - `project`: `team` (FK), `owner`, `editor`, `viewer`, `team_member`
/// - `file`: `project` (FK), `owner` (FK), `editor`, `commenter`, `viewer`,
///   `link_edit`, `link_comment`, `link_view`, `banned`
/// - `branch`: `file` (FK), `owner`, `banned`
/// - `library`: `file` (FK), `consumer`
pub fn figcraft_model() -> AccessModel {
    let relations = vec![
        // Org
        RelationDef::new("org", "admin", vec![RelTarget::entity("user")]),
        RelationDef::new("org", "member", vec![RelTarget::entity("user")]),
        // Team
        RelationDef::new("team", "org", vec![RelTarget::entity("org")]),
        RelationDef::new("team", "admin", vec![RelTarget::entity("user")]),
        RelationDef::new(
            "team",
            "member",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("team", "member"),
            ],
        ),
        // Project
        RelationDef::new("project", "team", vec![RelTarget::entity("team")]),
        RelationDef::new("project", "owner", vec![RelTarget::entity("user")]),
        RelationDef::new(
            "project",
            "editor",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("team", "member"),
            ],
        ),
        RelationDef::new(
            "project",
            "viewer",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("team", "member"),
            ],
        ),
        // File: accounts + zero-account share links + explicit bans
        RelationDef::new("file", "project", vec![RelTarget::entity("project")]),
        RelationDef::new(
            "file",
            "owner",
            vec![RelTarget::entity("user"), RelTarget::entity("link")],
        ),
        RelationDef::new(
            "file",
            "editor",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("team", "member"),
            ],
        ),
        RelationDef::new(
            "file",
            "commenter",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("team", "member"),
            ],
        ),
        RelationDef::new(
            "file",
            "viewer",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("team", "member"),
                RelTarget::wildcard("user"),
            ],
        ),
        RelationDef::new("file", "link_edit", vec![RelTarget::entity("link")]),
        RelationDef::new("file", "link_comment", vec![RelTarget::entity("link")]),
        RelationDef::new("file", "link_view", vec![RelTarget::entity("link")]),
        RelationDef::new(
            "file",
            "banned",
            vec![RelTarget::entity("user"), RelTarget::entity("link")],
        ),
        // Branch
        RelationDef::new("branch", "file", vec![RelTarget::entity("file")]),
        RelationDef::new("branch", "owner", vec![RelTarget::entity("user")]),
        RelationDef::new("branch", "banned", vec![RelTarget::entity("user")]),
        // Library
        RelationDef::new("library", "file", vec![RelTarget::entity("file")]),
        RelationDef::new(
            "library",
            "consumer",
            vec![
                RelTarget::entity("user"),
                RelTarget::entity("link"),
                RelTarget::subject_set("team", "member"),
            ],
        ),
    ];

    let permissions = vec![
        // Org admin manages org/billing/users, NOT private design file contents (#1866).
        PermissionDef::new("org", "manage_org", Expr::rel("admin")),
        PermissionDef::new(
            "org",
            "view_org",
            Expr::any_of(vec![Expr::rel("admin"), Expr::rel("member")]),
        ),
        // Team
        PermissionDef::new(
            "team",
            "manage_team",
            Expr::any_of(vec![
                Expr::rel("admin"),
                Expr::through("org", vec![ArrowTarget::new("org", "manage_org")]),
            ]),
        ),
        PermissionDef::new(
            "team",
            "view_team",
            Expr::any_of(vec![Expr::rel("admin"), Expr::rel("member")]),
        ),
        // Project
        PermissionDef::new("project", "manage", Expr::rel("owner")),
        PermissionDef::new(
            "project",
            "edit",
            Expr::any_of(vec![Expr::rel("owner"), Expr::rel("editor")]),
        ),
        PermissionDef::new(
            "project",
            "view",
            Expr::any_of(vec![
                Expr::rel("owner"),
                Expr::rel("editor"),
                Expr::rel("viewer"),
            ]),
        ),
        // File
        PermissionDef::new(
            "file",
            "manage",
            Expr::rel("owner").unless(Expr::rel("banned")),
        ),
        PermissionDef::new(
            "file",
            "edit",
            Expr::any_of(vec![
                Expr::rel("owner"),
                Expr::rel("editor"),
                Expr::rel("link_edit"),
                Expr::through("project", vec![ArrowTarget::new("project", "edit")]),
            ])
            .unless(Expr::rel("banned")),
        ),
        PermissionDef::new(
            "file",
            "comment",
            Expr::any_of(vec![
                Expr::rel("owner"),
                Expr::rel("editor"),
                Expr::rel("commenter"),
                Expr::rel("link_edit"),
                Expr::rel("link_comment"),
                Expr::through("project", vec![ArrowTarget::new("project", "edit")]),
            ])
            .unless(Expr::rel("banned")),
        ),
        PermissionDef::new(
            "file",
            "view",
            Expr::any_of(vec![
                Expr::rel("owner"),
                Expr::rel("editor"),
                Expr::rel("commenter"),
                Expr::rel("viewer"),
                Expr::rel("link_edit"),
                Expr::rel("link_comment"),
                Expr::rel("link_view"),
                Expr::through("project", vec![ArrowTarget::new("project", "view")]),
            ])
            .unless(Expr::rel("banned")),
        ),
        // Branch: inherits file edit/view unless banned on the branch or file.
        PermissionDef::new(
            "branch",
            "edit",
            Expr::any_of(vec![
                Expr::rel("owner"),
                Expr::through("file", vec![ArrowTarget::new("file", "edit")]),
            ])
            .unless(Expr::rel("banned")),
        ),
        PermissionDef::new(
            "branch",
            "merge",
            Expr::through("file", vec![ArrowTarget::new("file", "edit")])
                .unless(Expr::rel("banned")),
        ),
        // Library: read-only consumption without granting file edit.
        PermissionDef::new(
            "library",
            "consume",
            Expr::any_of(vec![
                Expr::rel("consumer"),
                Expr::through("file", vec![ArrowTarget::new("file", "view")]),
            ]),
        ),
    ];

    let column_relations = vec![
        ColumnRelation::new("team", "org", "org"),
        ColumnRelation::new("project", "team", "team"),
        ColumnRelation::new("file", "project", "project"),
        ColumnRelation::new("file", "owner", "user"),
        ColumnRelation::new("branch", "file", "file"),
        ColumnRelation::new("library", "file", "file"),
    ];

    AccessModel::compile_with_columns(relations, permissions, column_relations)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Actor, Authorizer, InMemoryStore, Subject, Transaction, Tuple};

    #[test]
    fn figcraft_hierarchy_share_links_bans_and_admin_separation() {
        let model = figcraft_model();
        let mut store = InMemoryStore::new();
        let ns = "acme";

        let mut tx = Transaction::new();
        tx.grant(Tuple::new(
            ns,
            "org",
            "o1",
            "admin",
            Subject::direct("user", "ops_admin"),
        ))
        .grant(Tuple::new(
            ns,
            "team",
            "design",
            "member",
            Subject::direct("user", "ada"),
        ))
        .grant(Tuple::new(
            ns,
            "project",
            "mobile",
            "editor",
            Subject::subject_set("team", "design", "member"),
        ))
        .set_fk(ns, "team", "design", "org", "org", Some("o1".into()))
        .set_fk(
            ns,
            "project",
            "mobile",
            "team",
            "team",
            Some("design".into()),
        )
        .set_fk(
            ns,
            "file",
            "f1",
            "project",
            "project",
            Some("mobile".into()),
        )
        .set_fk(ns, "file", "f1", "owner", "user", Some("creator".into()))
        .set_fk(ns, "branch", "b1", "file", "file", Some("f1".into()))
        .set_fk(ns, "library", "ds1", "file", "file", Some("f1".into()))
        // Zero-account expiring comment link (expires at t = 100)
        .grant(
            Tuple::new(
                ns,
                "file",
                "f1",
                "link_comment",
                Subject::direct("link", "code-abc"),
            )
            .with_expiry(100),
        )
        // Read-only library consumer
        .grant(Tuple::new(
            ns,
            "library",
            "ds1",
            "consumer",
            Subject::direct("user", "eng_bob"),
        ));
        store.commit(&model, tx).unwrap();

        let ops_admin = Actor::new("user", "ops_admin");
        let ada = Actor::new("user", "ada");
        let eng_bob = Actor::new("user", "eng_bob");
        let link = Actor::new("link", "code-abc");

        let auth = Authorizer::new(&model, &store);

        // #1866: Org admin manages org & team, but CANNOT view private design files.
        assert!(auth.check(ns, &ops_admin, "org", "o1", "manage_org", 50));
        assert!(auth.check(ns, &ops_admin, "team", "design", "manage_team", 50));
        assert!(!auth.check(ns, &ops_admin, "file", "f1", "view", 50));

        // Ada inherits file & branch edit via team:design#member -> project:mobile#editor -> file:f1.
        assert!(auth.check(ns, &ada, "file", "f1", "edit", 50));
        assert!(auth.check(ns, &ada, "branch", "b1", "merge", 50));

        // Zero-account share link can comment & view before t=100, never edit, and expires strictly at t=100.
        assert!(auth.check(ns, &link, "file", "f1", "view", 99));
        assert!(auth.check(ns, &link, "file", "f1", "comment", 99));
        assert!(!auth.check(ns, &link, "file", "f1", "edit", 99));
        assert!(!auth.check(ns, &link, "file", "f1", "view", 100));
        assert!(!auth.check(ns, &link, "file", "f1", "comment", 100));

        // Library consumer can consume library without editing or viewing the underlying file.
        assert!(auth.check(ns, &eng_bob, "library", "ds1", "consume", 50));
        assert!(!auth.check(ns, &eng_bob, "file", "f1", "view", 50));

        // Explicit ban dominates inherited team membership immediately in one atomic tx.
        let mut ban_tx = Transaction::new();
        ban_tx.grant(Tuple::new(
            ns,
            "file",
            "f1",
            "banned",
            Subject::direct("user", "ada"),
        ));
        store.commit(&model, ban_tx).unwrap();
        let auth = Authorizer::new(&model, &store);
        assert!(!auth.check(ns, &ada, "file", "f1", "view", 50));
        assert!(!auth.check(ns, &ada, "file", "f1", "edit", 50));
        assert!(!auth.check(ns, &ada, "branch", "b1", "merge", 50));

        // Fail-closed unknown permission.
        assert!(!auth.check(ns, &ada, "file", "f1", "nonexistent_perm", 50));

        // Namespace isolation: another tenant sees nothing.
        assert!(!auth.check("other-org", &ops_admin, "org", "o1", "manage_org", 50));
    }

    #[test]
    #[ignore = "benchmark: run with cargo test --release -- --ignored --nocapture"]
    fn bench_figcraft_10k_files() {
        use std::time::Instant;

        let model = figcraft_model();
        let mut store = InMemoryStore::new();
        let ns = "bench";

        let mut tx = Transaction::new();
        for t in 0..20 {
            tx.set_fk(ns, "team", format!("t{t}"), "org", "org", Some("o1".into()));
            tx.grant(Tuple::new(
                ns,
                "team",
                format!("t{t}"),
                "member",
                Subject::direct("user", format!("u{t}")),
            ));
        }
        let mut file_ids = Vec::with_capacity(10_000);
        for p in 0..100 {
            let team = format!("t{}", p % 20);
            tx.set_fk(
                ns,
                "project",
                format!("p{p}"),
                "team",
                "team",
                Some(team.clone()),
            );
            tx.grant(Tuple::new(
                ns,
                "project",
                format!("p{p}"),
                "editor",
                Subject::subject_set("team", team, "member"),
            ));
            for f in 0..100 {
                let fid = format!("f{p}_{f}");
                tx.set_fk(
                    ns,
                    "file",
                    fid.clone(),
                    "project",
                    "project",
                    Some(format!("p{p}")),
                );
                tx.set_fk(
                    ns,
                    "file",
                    fid.clone(),
                    "owner",
                    "user",
                    Some("owner".into()),
                );
                file_ids.push(fid);
            }
        }
        store.commit(&model, tx).unwrap();

        let auth = Authorizer::new(&model, &store);
        let u0 = Actor::new("user", "u0");
        let outsider = Actor::new("user", "outsider");

        let iters = 10_000u32;
        let t0 = Instant::now();
        let mut allow_cnt = 0u32;
        for i in 0..iters {
            if auth.check(
                ns,
                &u0,
                "file",
                &file_ids[(i as usize) % file_ids.len()],
                "edit",
                10,
            ) {
                allow_cnt += 1;
            }
        }
        let allow_us = t0.elapsed().as_secs_f64() * 1e6 / f64::from(iters);

        let t1 = Instant::now();
        let mut deny_cnt = 0u32;
        for i in 0..iters {
            if !auth.check(
                ns,
                &outsider,
                "file",
                &file_ids[(i as usize) % file_ids.len()],
                "view",
                10,
            ) {
                deny_cnt += 1;
            }
        }
        let deny_us = t1.elapsed().as_secs_f64() * 1e6 / f64::from(iters);

        let t2 = Instant::now();
        let visible = auth.lookup_resources(ns, &u0, "file", "edit", &file_ids, 10);
        let lookup_ms = t2.elapsed().as_secs_f64() * 1e3;

        assert_eq!(visible.len(), 500);
        assert_eq!(deny_cnt, iters);
        assert!(allow_cnt > 0);
        println!(
            "10,000 files (20 teams, 100 projects): point_check={allow_us:.2}us | outsider_deny={deny_us:.2}us | lookup_resources(10k)={lookup_ms:.2}ms ({} visible)",
            visible.len()
        );
    }
}
