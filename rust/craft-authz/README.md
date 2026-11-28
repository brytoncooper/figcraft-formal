# `craft-authz` (Pure-Rust Embedded ReBAC Prototype)

A zero-dependency, `#![forbid(unsafe_code)]` pure-Rust reference prototype of transactional embedded ReBAC for [`storytold/figcraft#742`](https://github.com/storytold/figcraft/issues/742) and [`#1866`](https://github.com/storytold/figcraft/issues/1866), implementing the exact formal semantics proved in the 27 zero-`sorry` Lean 4 theorems of [`dads-framework/formal/access-proofs`](https://github.com/brytoncooper/dads-framework/blob/main/formal/access-proofs/README.md).

## Declarative DSL (`access_schema!`)

```rust
let model = access_schema! {
    actor user;
    actor link;

    resource org {
        roles { admin: user, member: user, }
        can { manage_org = admin, view_org = admin | member, }
    }

    resource team {
        fk org -> org;
        roles { admin: user, member: user | team::member [expiring], }
        can { manage_team = admin | org->manage_org, view_team = admin | member, }
    }

    resource file {
        fk project -> project;
        fk owner -> user;
        roles {
            owner: user | link,
            editor: user | team::member [expiring],
            link_comment: link [expiring],
            banned: user | link,
        }
        can {
            edit = (owner | editor | project->edit) - banned,
            comment = (owner | editor | link_comment | project->edit) - banned,
        }
    }
}?;
```

## Policy Testing Harness (`AccessHarness` & `assert_matrix!`)

```rust
let mut access = AccessHarness::new(&model).with_namespace("acme");
access.grant("file", "f1", "link_comment").expiring_in("30m")?.to_entity("link", "code-abc")?;

assert_matrix!(
    access, "file", "f1",
    &["manage", "edit", "comment", "view"],
    &[
        (&creator,   &[Allow, Allow, Allow, Allow]),
        (&ada,       &[Deny,  Allow, Allow, Allow]),
        (&link,      &[Deny,  Deny,  Allow, Allow]),
        (&ops_admin, &[Deny,  Deny,  Deny,  Deny]),
    ]
);

access.advance_time("90m")?;
assert_cannot!(access, &link, "file", "f1", "comment");
```

Failed assertions print the full recursive `PermissionTrace` tree (`ALLOW` / `DENY` / `BLOCKED` / `expired 1h ago: ...` / `no active parent relationship`) or a formatted matrix diff table (`allow (got deny)`).

## Highlights

- **Zero external crate dependencies** (`std` only), `#![forbid(unsafe_code)]`, zero `unwrap`/`expect`/`panic` in library code.
- **Pluggable `AccessStore` trait** with transactional `InMemoryStore` (forward, reverse, and reverse-FK indexes) so SQLite, Postgres, or MySQL adapters plug behind the same contract.
- **Emitters (`src/emit.rs`):** `format_access_tree(&model)` renders a deterministic ASCII hierarchy tree with `[inherited]` / `[inherited+local]` / `[local]` tags; `emit_zed(&model)` emits valid SpiceDB `.zed` text with `use expiration`.
- **Composable scenarios (`AccessScenario` + `prove_scenario`):** Write a policy test once with `include()` and execute it identically across any `AccessStore` backend.
- **Concrete FigCraft model (`src/figcraft.rs`):** Unifies `org -> team -> project -> file -> branch / library`, zero-account expiring share links, admin-vs-content separation (`#1866`), and `.unless(banned)` ban dominance.

## Verified Results

- **Lean 4 differential oracle (`tests/lean4_oracle.rs`):** 200 randomized graphs (recursive folders with cycles, mutually nested groups, wildcards, `.unless(banned)`, `throughAll` including 0-edge fail-closed cases, exact `expires_at <= now` cutoffs): **15,000 point checks + 2,000 resource lookups, 0 mismatches** against `dads-access-oracle`.
- **10,000-file release benchmark (`bench_figcraft_10k_files`, 20 teams, 100 projects, 10k files):**
  - `check(user, file#edit)` via `team#member -> project#editor -> file`: **2.82 µs**
  - `check(outsider, file#view)` deny: **1.71 µs**
  - `lookup_resources(10,000 files)` returning 500 visible files: **7.91 ms**

## Run

```bash
# Unit tests + DSL/harness tests + Lean 4 differential oracle (if DADS_ACCESS_ORACLE is available)
cargo test -- --nocapture

# 10,000-file release benchmark
cargo test --release bench_figcraft_10k_files -- --ignored --nocapture
```
