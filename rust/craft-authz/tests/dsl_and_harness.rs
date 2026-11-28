//! Integration tests for the declarative `access_schema!` DSL, inheritance, recursive cycles,
//! `every(parent)` non-vacuity, explain trees, matrix diff tables, and compile-time errors.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use craft_authz::{
    AccessHarness, AccessModel, AccessScenario, Actor, CompileError, InMemoryStore,
    MatrixDecision::{Allow, Deny},
    Subject, access_schema, assert_can, assert_cannot, assert_matrix, assert_scenario,
    assert_visible, emit_zed, format_access_tree,
};

fn build_workspace_schema() -> AccessModel {
    access_schema! {
        actor user;

        resource group {
            roles {
                member: user | user:* | group::member [expiring],
            }
            can {
                read = member,
            }
        }

        resource workspace {
            roles {
                owner: user [expiring],
                member: user | group::member | user:* [expiring],
                banned: user,
            }
            can {
                view = (owner | member) - banned,
                admin = owner - banned,
            }
        }

        resource folder {
            roles {
                parent: workspace | folder,
                viewer: user [expiring],
            }
            can {
                view = viewer | parent->view,
            }
        }

        resource document {
            roles {
                parent: workspace | folder,
                viewer: user | group::member | user:* [expiring],
                approver: user,
                banned: user,
            }
            can {
                view = (parent->view | viewer) - banned,
                strict_view = every(parent)->view,
                publish = (viewer & approver) - banned,
            }
        }
    }
    .unwrap()
}

#[test]
fn cycles_groups_expiry_bans_and_explain_trees() {
    let model = build_workspace_schema();
    let mut access = AccessHarness::new(&model);
    let alice = Actor::new("user", "alice");
    let bob = Actor::new("user", "bob");
    let stranger = Actor::new("user", "stranger");

    access
        .grant("workspace", "ws-1", "owner")
        .to_actor(&alice)
        .unwrap();
    access
        .grant("folder", "f1", "parent")
        .to_entity("workspace", "ws-1")
        .unwrap();
    access
        .grant("folder", "f2", "parent")
        .to_entity("folder", "f1")
        .unwrap();
    // Deliberate folder cycle: f1 -> f2 -> f1
    access
        .grant("folder", "f1", "parent")
        .to_entity("folder", "f2")
        .unwrap();
    access
        .grant("document", "doc-1", "parent")
        .to_entity("folder", "f2")
        .unwrap();

    // Expiring group membership + direct approver for Bob
    access
        .grant("group", "team-1", "member")
        .expiring_in("1h")
        .unwrap()
        .to_actor(&bob)
        .unwrap();
    access
        .grant("document", "doc-1", "viewer")
        .to_members("group", "team-1", "member")
        .unwrap();
    access
        .grant("document", "doc-1", "approver")
        .to_actor(&bob)
        .unwrap();

    assert_can!(access, &alice, "document", "doc-1", "view");
    assert_can!(access, &bob, "document", "doc-1", "publish");
    assert_cannot!(access, &stranger, "document", "doc-1", "view");
    assert_visible!(access, &alice, "document", "view", &["doc-1"]);

    // Advance virtual clock past 1h: Bob's group membership expires with elapsed witness
    access.advance_time("2h").unwrap();
    assert_cannot!(access, &bob, "document", "doc-1", "view");
    assert_cannot!(access, &bob, "document", "doc-1", "publish");
    let exp_err = access
        .check_can(&bob, "document", "doc-1", "view")
        .unwrap_err()
        .to_string();
    assert!(
        exp_err.contains("expired 1h ago: group:team-1#member@user:bob"),
        "expected expired group witness, got:\n{exp_err}"
    );

    // Non-vacuous every(parent) on orphan doc explains missing parent relationship
    let orphan_err = access
        .check_can(&alice, "document", "orphan-doc", "strict_view")
        .unwrap_err()
        .to_string();
    assert!(
        orphan_err.contains("no active parent relationship"),
        "expected missing parent explanation, got:\n{orphan_err}"
    );
}

#[test]
fn permission_matrix_and_diff_table_on_mismatch() {
    let model = build_workspace_schema();
    let mut access = AccessHarness::new(&model);
    let owner = Actor::new("user", "owner");
    let publisher = Actor::new("user", "publisher");
    let stranger = Actor::new("user", "stranger");

    access
        .grant("workspace", "ws-1", "owner")
        .to_actor(&owner)
        .unwrap();
    access
        .grant("document", "doc-1", "parent")
        .to_entity("workspace", "ws-1")
        .unwrap();
    access
        .grant("document", "doc-1", "viewer")
        .to_actor(&publisher)
        .unwrap();
    access
        .grant("document", "doc-1", "approver")
        .to_actor(&publisher)
        .unwrap();

    assert_matrix!(
        access,
        "document",
        "doc-1",
        &["view", "strict_view", "publish"],
        &[
            (&owner, &[Allow, Allow, Deny]),
            (&publisher, &[Allow, Deny, Allow]),
            (&stranger, &[Deny, Deny, Deny]),
        ]
    );

    let err = access
        .check_matrix(
            "document",
            "doc-1",
            &["view", "publish"],
            &[(&owner, &[Allow, Allow])],
        )
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("allow (got deny)"),
        "expected diff table, got:\n{err}"
    );
}

#[test]
fn inherit_all_and_selective_list_with_tree_and_zed() {
    let model = access_schema! {
        actor user;

        resource organization {
            roles {
                admin: user,
                member: user,
            }
            can {
                manage = admin,
                view = admin | member,
            }
        }

        resource task {
            fk organization -> organization;
            inherit organization => all;
            roles {
                assignee: user,
                blocked: user,
            }
            can {
                edit = (assignee | organization->manage) - blocked,
            }
        }

        resource billing {
            fk organization -> organization;
            inherit organization => [manage];
            roles {
                accountant: user,
            }
            can {
                view = accountant,
            }
        }
    }
    .unwrap();

    let tree = format_access_tree(&model);
    assert!(tree.contains("organization"));
    assert!(tree.contains("manage = organization->manage [inherited]"));
    assert!(tree.contains("view = accountant [local]"));

    let zed = emit_zed(&model);
    assert!(zed.contains("definition organization {"));
    assert!(zed.contains("permission manage = organization->manage"));

    let mut scenario = AccessScenario::new("selective billing inheritance");
    scenario
        .set_fk("task", "t1", "organization", "organization", Some("o1"))
        .set_fk("billing", "b1", "organization", "organization", Some("o1"))
        .grant(
            "organization",
            "o1",
            "member",
            Subject::direct("user", "m1"),
        )
        .grant("organization", "o1", "admin", Subject::direct("user", "a1"))
        .expect_can(Actor::new("user", "m1"), "task", "t1", "view")
        .expect_cannot(Actor::new("user", "m1"), "billing", "b1", "view")
        .expect_can(Actor::new("user", "a1"), "billing", "b1", "manage")
        .expect_cannot(Actor::new("user", "a1"), "billing", "b1", "view");

    assert_scenario!(&model, InMemoryStore::new(), &scenario);
}

#[test]
fn compiler_rejects_invalid_schemas() {
    let dup = access_schema! {
        actor user;
        resource user {}
    };
    assert_eq!(
        dup.unwrap_err(),
        CompileError::DuplicateEntity("user".into())
    );

    let missing_inh = access_schema! {
        actor user;
        resource org {
            roles { admin: user, }
            can { manage = admin, }
        }
        resource billing {
            fk org -> org;
            inherit org => [nonexistent];
        }
    };
    assert_eq!(
        missing_inh.unwrap_err(),
        CompileError::MissingInheritedPermission {
            entity: "billing".into(),
            relation: "org".into(),
            permission: "nonexistent".into(),
        }
    );

    let unknown_rel = access_schema! {
        actor user;
        resource doc {
            can { view = ghost, }
        }
    };
    assert_eq!(
        unknown_rel.unwrap_err(),
        CompileError::UnknownRelation {
            entity: "doc".into(),
            permission: "view".into(),
            relation: "ghost".into(),
        }
    );
}
