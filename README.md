# figcraft-formal

Companion model-level Lean 4 proofs and Quint protocol simulations targeting [storytold/figcraft#1819](https://github.com/storytold/figcraft/issues/1819), [#2041](https://github.com/storytold/figcraft/issues/2041), and [#1313](https://github.com/storytold/figcraft/issues/1313).

Kept out of the main Rust repository so FigCraft CI requires no extra toolchains.

## Contents

| Directory | Tool | Scope | Build / Run Time |
|---|---|---|---|
| `lean/` | Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`, zero custom axioms) | Model-level left-inverse round-trip for value-checked mirror deltas (`DeltaCodec.lean`), `.figcraft` format invariants (`FormatCodec.lean`), cost-monad step bounds (`Cost.lean`), CoW `Arc` sharing observational equivalence (`StructuralSharing.lean`), and lazy image loading + bounded encoded LRU + streaming pass-through save with undo pinning (`LazyImages.lean`). | ~3.5 s clean build |
| `quint/` | Quint (`0.35.0`) | Bounded random simulations of: (1) mixed Delta v3 and Legacy v2 collab sync (`figcraft_delta_sync.qnt`), and (2) concurrent lazy image store reads, bounded encoded-byte LRU eviction, undo-history pinning, and 3-phase atomic streaming in-place save (`figcraft_lazy_images.qnt`). | ~2.3 s typecheck, ~4–7 s per simulation |

## Scope Boundaries

- `lean/FigCraftFormal/DeltaCodec.lean` models the abstract record codec behind PR 1 (`CatchUp::DeltaSnapshot`). It does not mechanically verify Rust serialization, Kahn's topological sort, or `Document` metadata.
- `lean/FigCraftFormal/FormatCodec.lean` models PR 2 (`crates/format/src/compact/`): default-override reversal, self-mirror and 2-cycle rejection, one-hop acyclic mirror resolution, `materializedBudget` monotonicity / encode-decode budget soundness, and save/reload/resave idempotence.
- `lean/FigCraftFormal/StructuralSharing.lean` models PR 3 (`crates/doc`) copy-on-write `Arc` sharing.
- `lean/FigCraftFormal/LazyImages.lean` models `#1313` (`crates/doc`, `crates/format`, `crates/engine`): bounded encoded-byte LRU accounting and capacity invariants, per-member decompression cap soundness, content-hash integrity, lazy-vs-eager observational equivalence, and streaming pass-through save with undo pinning.
- `lean/FigCraftFormal/HeapGrowth.lean` models `#2041` (`crates/collab/src/heap.rs`): WASM geometric pre-growth bounds (`MAX_STEP` cap, monotonicity, ≥1.5× geometric page step, linear cap above `2 * MAX_STEP`), balanced `reading()` RAII guard nesting, and OOM-exhaustion retry suppression.
- `quint/figcraft_delta_sync.qnt` and `quint/figcraft_lazy_images.qnt` check safety invariants under random trace sampling, not exhaustive model checking or temporal liveness.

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
```
