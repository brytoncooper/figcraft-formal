# figcraft-formal

Companion model-level Lean 4 proofs, Quint protocol simulations, and a pure-Rust ReBAC authorization prototype targeting [storytold/figcraft#1819](https://github.com/storytold/figcraft/issues/1819), [#2041](https://github.com/storytold/figcraft/issues/2041), [#1313](https://github.com/storytold/figcraft/issues/1313), [#2366](https://github.com/storytold/figcraft/issues/2366), [#2384](https://github.com/storytold/figcraft/issues/2384), [#1250](https://github.com/storytold/figcraft/issues/1250) / [#501](https://github.com/storytold/figcraft/issues/501), and [#742](https://github.com/storytold/figcraft/issues/742) / [#1866](https://github.com/storytold/figcraft/issues/1866).

Kept out of the main Rust repository so FigCraft CI requires no extra toolchains.

## Contents

| Directory | Tool | Scope | Build / Run Time |
|---|---|---|---|
| `lean/` | Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`, zero custom axioms) | Model-level proofs for mirror delta round-trip (`DeltaCodec.lean`), `.figcraft` format invariants (`FormatCodec.lean`), cost bounds (`Cost.lean`), CoW `Arc` sharing (`StructuralSharing.lean`), lazy image loading + bounded LRU + streaming save (`LazyImages.lean`), WASM heap growth (`HeapGrowth.lean`), web host confirmed saves (`ConfirmedSave.lean`), `.fig` round-trip & `--strict` export safety (`FigRoundTrip.lean`), and retained render sensitivity caching + culling soundness (`RetainedRender.lean`). | ~3.5 s clean build |
| `quint/` | Quint (`0.35.0`) | Bounded random simulations of: (1) mixed Delta v3 and Legacy v2 collab sync (`figcraft_delta_sync.qnt`), (2) lazy image store + bounded LRU + 3-phase atomic streaming save (`figcraft_lazy_images.qnt`), (3) web host confirmed-save state machine (`figcraft_confirmed_save.qnt`), and (4) retained render page-scoped sensitivity cache (`figcraft_retained_render.qnt`). | ~2 s typecheck, <1 s per simulation |
| `rust/craft-authz/` | Pure Rust (`edition = "2024"`, `#![forbid(unsafe_code)]`, zero external crates) | Transactional embedded ReBAC reference prototype for `#742` / `#1866` (`org -> team -> project -> file -> branch / library`, expiring share links, admin-vs-content separation, `.unless(banned)`). Differentially verified against the compiled Lean 4 oracle (`dads-access-oracle`, 200 randomized cyclic/wildcard/ban/expiry graphs: 15,000 point checks + 2,000 lookups, 0 mismatches). | <1 s build, ~2.8 µs/check |

## Scope Boundaries

- `lean/FigCraftFormal/DeltaCodec.lean` models the abstract record codec behind PR 1 (`CatchUp::DeltaSnapshot`). It does not mechanically verify Rust serialization, Kahn's topological sort, or `Document` metadata.
- `lean/FigCraftFormal/FormatCodec.lean` models PR 2 (`crates/format/src/compact/`): default-override reversal, self-mirror and 2-cycle rejection, one-hop acyclic mirror resolution, `materializedBudget` monotonicity / encode-decode budget soundness, and save/reload/resave idempotence.
- `lean/FigCraftFormal/StructuralSharing.lean` models PR 3 (`crates/doc`) copy-on-write `Arc` sharing.
- `lean/FigCraftFormal/LazyImages.lean` models `#1313` (`crates/doc`, `crates/format`, `crates/engine`): bounded encoded-byte LRU accounting and capacity invariants, per-member decompression cap soundness, content-hash integrity, lazy-vs-eager observational equivalence, and streaming pass-through save with undo pinning.
- `lean/FigCraftFormal/HeapGrowth.lean` models `#2041` (`crates/collab/src/heap.rs`): WASM geometric pre-growth bounds (`MAX_STEP` cap, monotonicity, ≥1.5× geometric page step, linear cap above `2 * MAX_STEP`), balanced `reading()` RAII guard nesting, and OOM-exhaustion retry suppression.
- `lean/FigCraftFormal/ConfirmedSave.lean` and `quint/figcraft_confirmed_save.qnt` model `#2366` (`apps/figcraft-web`): opt-in confirmed saves, keeping `dirty` across in-flight edits/failures/timeouts, `hostFile` commit only on matching `saved {id}`, stale/duplicate/superseded ack isolation, and `figcraft:open` invalidation.
- `lean/FigCraftFormal/FigRoundTrip.lean` models `#2384` (`crates/format/src/fig`, `apps/figcraft-cli`): exact export/import round-trip for `ImageFilters` (including tint sign polarity), `TextTypography`, `VariableMeta`, and `PrototypeDevice`, plus `--strict` export abort preserving disk contents.
- `lean/FigCraftFormal/RetainedRender.lean` and `quint/figcraft_retained_render.qnt` model `#1250` / `#501` (`crates/render`): viewport bounding-box culling pixel equivalence, page-scoped sensitivity isolation, and `(docId, pageId)` cache soundness across zoom/pan frames.
- All Quint specs check safety invariants under random trace sampling, not exhaustive model checking or temporal liveness.

## Reproduce

```bash
# Lean 4 proofs (requires Lean 4 / lake; zero external packages)
cd lean && lake build

# Quint typecheck and simulations
npx -y @informalsystems/quint typecheck quint/figcraft_delta_sync.qnt
npx -y @informalsystems/quint run --max-samples=2000 --max-steps=40 --seed=42 \
  --invariant=inv_all quint/figcraft_delta_sync.qnt

npx -y @informalsystems/quint typecheck quint/figcraft_lazy_images.qnt
npx -y @informalsystems/quint run --max-samples=3000 --max-steps=50 --seed=42 \
  --invariant=inv_all quint/figcraft_lazy_images.qnt

npx -y @informalsystems/quint typecheck quint/figcraft_confirmed_save.qnt
npx -y @informalsystems/quint run --max-samples=3000 --max-steps=50 --seed=42 \
  --invariant=allInvariants quint/figcraft_confirmed_save.qnt

npx -y @informalsystems/quint typecheck quint/figcraft_retained_render.qnt
npx -y @informalsystems/quint run --max-samples=3000 --max-steps=50 --seed=42 \
  --invariant=invExactMatch quint/figcraft_retained_render.qnt

# Pure-Rust ReBAC authorization prototype (#742 / #1866)
cd rust/craft-authz
cargo test -- --nocapture
cargo test --release bench_figcraft_10k_files -- --ignored --nocapture
```
