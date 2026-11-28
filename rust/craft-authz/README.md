# `craft-authz` (Pure-Rust Embedded ReBAC Prototype)

A zero-dependency, `#![forbid(unsafe_code)]` pure-Rust reference prototype of transactional embedded ReBAC for [`storytold/figcraft#742`](https://github.com/storytold/figcraft/issues/742) and [`#1866`](https://github.com/storytold/figcraft/issues/1866), implementing the exact formal semantics proved in the 27 zero-`sorry` Lean 4 theorems of [`dads-framework/formal/access-proofs`](https://github.com/brytoncooper/dads-framework/blob/main/formal/access-proofs/README.md).

## Highlights

- **Zero external crate dependencies** (`std` only) and `#![forbid(unsafe_code)]`.
- **Single-transaction semantics ("one guest list"):** grants, revocations, bans, and direct foreign-key `ColumnRelation` updates commit atomically with zero outbox lag.
- **Concrete FigCraft model (`src/figcraft.rs`):** unifies `org -> team -> project -> file -> branch / library`, existing zero-account share links (`link_edit` / `link_comment` / `link_view` with exact `expires_at` cutoff), admin-vs-content separation (`#1866`), and `.unless(banned)` ban dominance.
- **Differentially verified against the compiled Lean 4 oracle (`tests/lean4_oracle.rs`):** randomized cyclic folders, mutually nested groups, wildcards, `.unless()` bans, `throughAll` (including 0-edge fail-closed cases), and exact `expires_at <= now` cutoffs.

## Verified Results

- **Lean 4 differential oracle (`tests/lean4_oracle.rs`):** 200 randomized graphs (recursive folders with cycles, mutually nested groups, wildcards, `.unless(banned)`, `throughAll` including 0-edge fail-closed cases, exact `expires_at <= now` cutoffs): **15,000 point checks + 2,000 resource lookups, 0 mismatches** against `dads-access-oracle`.
- **10,000-file release benchmark (`bench_figcraft_10k_files`, 20 teams, 100 projects, 10k files):**
  - `check(user, file#edit)` via `team#member -> project#editor -> file`: **2.82 µs**
  - `check(outsider, file#view)` deny: **1.71 µs**
  - `lookup_resources(10,000 files)` returning 500 visible files: **7.91 ms**

## Run

```bash
# Unit tests + FigCraft scenarios + Lean 4 differential oracle (if DADS_ACCESS_ORACLE is available)
cargo test -- --nocapture

# 10,000-file release benchmark
cargo test --release bench_figcraft_10k_files -- --ignored --nocapture
```
