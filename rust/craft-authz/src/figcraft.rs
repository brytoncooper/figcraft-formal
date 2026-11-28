//! Concrete FigCraft authorization schema (`#742`, `#1866`) written in the declarative
//! `access_schema!` DSL.
//!
//! Unifies accounts, organizations, teams, projects, files, branches, libraries,
//! zero-account expiring share links, and explicit bans in one small ReBAC graph
//! while preserving admin-vs-content separation (`#1866`).

use crate::access_schema;
use crate::model::{AccessModel, CompileError};

/// Compile the FigCraft authorization schema using the declarative `access_schema!` DSL.
pub fn try_figcraft_model() -> Result<AccessModel, CompileError> {
    access_schema! {
        actor user;
        actor link;

        resource org {
            roles {
                admin: user,
                member: user,
            }
            can {
                // Org admin manages org/billing/users, NOT private design file contents (#1866).
                manage_org = admin,
                view_org = admin | member,
            }
        }

        resource team {
            fk org -> org;
            roles {
                admin: user,
                member: user | team::member [expiring],
            }
            can {
                manage_team = admin | org->manage_org,
                view_team = admin | member,
            }
        }

        resource project {
            fk team -> team;
            roles {
                owner: user,
                editor: user | team::member [expiring],
                viewer: user | team::member [expiring],
            }
            can {
                manage = owner,
                edit = owner | editor,
                view = owner | editor | viewer,
            }
        }

        resource file {
            fk project -> project;
            fk owner -> user;
            roles {
                owner: user | link,
                editor: user | team::member [expiring],
                commenter: user | team::member [expiring],
                viewer: user | team::member | user:* [expiring],
                link_edit: link [expiring],
                link_comment: link [expiring],
                link_view: link [expiring],
                banned: user | link,
            }
            can {
                manage = owner - banned,
                edit = (owner | editor | link_edit | project->edit) - banned,
                comment = (owner | editor | commenter | link_edit | link_comment | project->edit) - banned,
                view = (owner | editor | commenter | viewer | link_edit | link_comment | link_view | project->view) - banned,
            }
        }

        resource branch {
            fk file -> file;
            roles {
                owner: user,
                banned: user,
            }
            can {
                edit = (owner | file->edit) - banned,
                merge = file->edit - banned,
            }
        }

        resource library {
            fk file -> file;
            roles {
                consumer: user | link | team::member [expiring],
            }
            can {
                consume = consumer | file->view,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

    use super::*;
    use crate::emit::{emit_zed, format_access_tree};
    use crate::testing::{AccessHarness, AccessScenario, MatrixDecision, prove_scenario};
    use crate::{
        Actor, Authorizer, InMemoryStore, Subject, Transaction, Tuple, assert_can, assert_cannot,
        assert_matrix, assert_scenario, assert_visible,
    };

    #[test]
    fn figcraft_policy_matrix_expiry_bans_and_explain_trees() {
        let model = try_figcraft_model().unwrap();
        let mut access = AccessHarness::new(&model).with_namespace("acme");

        access
            .grant("org", "o1", "admin")
            .to_user("ops_admin")
            .unwrap();
        access
            .grant("team", "design", "member")
            .to_user("ada")
            .unwrap();
        access
            .grant("project", "mobile", "editor")
            .to_members("team", "design", "member")
            .unwrap();
        access
            .set_fk("team", "design", "org", "org", Some("o1"))
            .unwrap();
        access
            .set_fk("project", "mobile", "team", "team", Some("design"))
            .unwrap();
        access
            .set_fk("file", "f1", "project", "project", Some("mobile"))
            .unwrap();
        access
            .set_fk("file", "f1", "owner", "user", Some("creator"))
            .unwrap();
        access
            .set_fk("branch", "b1", "file", "file", Some("f1"))
            .unwrap();
        access
            .set_fk("library", "ds1", "file", "file", Some("f1"))
            .unwrap();
        access
            .grant("file", "f1", "link_comment")
            .expiring_in("30m")
            .unwrap()
            .to_entity("link", "code-abc")
            .unwrap();
        access
            .grant("library", "ds1", "consumer")
            .to_user("eng_bob")
            .unwrap();

        let ops_admin = Actor::new("user", "ops_admin");
        let ada = Actor::new("user", "ada");
        let eng_bob = Actor::new("user", "eng_bob");
        let link = Actor::new("link", "code-abc");
        let creator = Actor::new("user", "creator");

        // Verify the full FigCraft file permission matrix in one declarative table.
        use MatrixDecision::{Allow, Deny};
        assert_matrix!(
            access,
            "file",
            "f1",
            &["manage", "edit", "comment", "view"],
            &[
                (&creator, &[Allow, Allow, Allow, Allow]),
                (&ada, &[Deny, Allow, Allow, Allow]),
                (&link, &[Deny, Deny, Allow, Allow]),
                (&ops_admin, &[Deny, Deny, Deny, Deny]),
                (&eng_bob, &[Deny, Deny, Deny, Deny]),
            ]
        );

        // #1866: org admin manages org/team without reading private files.
        assert_can!(access, &ops_admin, "org", "o1", "manage_org");
        assert_can!(access, &ops_admin, "team", "design", "manage_team");
        assert_can!(access, &ada, "branch", "b1", "merge");
        assert_can!(access, &eng_bob, "library", "ds1", "consume");
        assert_visible!(access, &ada, "file", "edit", &["f1"]);

        // Virtual clock expiration: link expires after 30m and explains exact elapsed age.
        access.advance_time("90m").unwrap();
        assert_cannot!(access, &link, "file", "f1", "comment");
        let expired_err = access
            .check_can(&link, "file", "f1", "comment")
            .unwrap_err()
            .to_string();
        assert!(
            expired_err.contains("expired 1h ago: file:f1#link_comment@link:code-abc"),
            "unexpected explain tree:\n{expired_err}"
        );

        // Explicit ban dominates inherited team membership and explains BLOCKED.
        access.grant("file", "f1", "banned").to_user("ada").unwrap();
        assert_cannot!(access, &ada, "file", "f1", "edit");
        assert_cannot!(access, &ada, "branch", "b1", "merge");
        let ban_err = access
            .check_can(&ada, "file", "f1", "edit")
            .unwrap_err()
            .to_string();
        assert!(
            ban_err.contains("BLOCKED") && ban_err.contains("file:f1#banned@user:ada"),
            "unexpected ban explain tree:\n{ban_err}"
        );

        // Revoking the ban immediately restores inherited access.
        access
            .revoke("file", "f1", "banned")
            .from_user("ada")
            .unwrap();
        assert_can!(access, &ada, "file", "f1", "edit");
    }

    #[test]
    fn figcraft_composable_scenarios_and_emitters() {
        let model = try_figcraft_model().unwrap();

        let tree = format_access_tree(&model);
        assert!(tree.contains("org"));
        assert!(tree.contains("└── team"));
        assert!(tree.contains("project"));
        assert!(tree.contains("[inherited+local]"));

        let zed = emit_zed(&model);
        assert!(zed.contains("use expiration"));
        assert!(zed.contains("definition file {"));
        assert!(zed.contains("relation link_comment: link with expiration"));
        assert!(zed.contains("permission merge = (file->edit) - (banned)"));

        let mut base = AccessScenario::new("base team setup");
        base.set_fk("project", "p1", "team", "team", Some("design"))
            .set_fk("file", "f1", "project", "project", Some("p1"))
            .grant(
                "project",
                "p1",
                "editor",
                Subject::subject_set("team", "design", "member"),
            )
            .grant_expiring(
                "team",
                "design",
                "member",
                Subject::direct("user", "ada"),
                "1h",
            );

        let mut full = AccessScenario::new("expiring team membership revokes file edit");
        full.include(&base)
            .expect_can(Actor::new("user", "ada"), "file", "f1", "edit")
            .expect_visible(Actor::new("user", "ada"), "file", "edit", &["f1"])
            .advance_time("2h")
            .expect_cannot(Actor::new("user", "ada"), "file", "f1", "edit")
            .expect_visible(Actor::new("user", "ada"), "file", "edit", &[]);

        assert_scenario!(&model, InMemoryStore::new(), &full);
        assert!(prove_scenario(&model, InMemoryStore::new(), &full).is_ok());
    }

    #[test]
    #[ignore = "benchmark: run with cargo test --release -- --ignored --nocapture"]
    fn bench_figcraft_10k_files() {
        use std::time::Instant;

        let model = try_figcraft_model().unwrap();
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
