# figcraft-formal

Companion model-level Lean 4 proofs and a Quint protocol simulation for the delta snapshot and structural sharing design targeting [storytold/figcraft#1819](https://github.com/storytold/figcraft/issues/1819) and [#2041](https://github.com/storytold/figcraft/issues/2041).

Kept out of the main Rust repository so FigCraft CI requires no extra toolchains.

## Contents

| Directory | Tool | Scope | Build / Run Time |
|---|---|---|---|
| `lean/` | Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`, zero custom axioms) | Model-level left-inverse round-trip for value-checked mirror deltas (including empty `overrides` sets), `.figcraft` format invariants (default-override reversal, cycle rejection, encode/decode budget monotonicity, and save idempotence), cost-monad step bounds (`<= 4N`, `<= 2R + 1`, `<= R + 2B + 1`), and observational equivalence and source isolation for PR 3 CoW `Arc` sharing. | ~3.5 s clean build |
| `quint/` | Quint (`0.35.0`) | Bounded random simulation of mixed Delta v3 and Legacy v2 clients, concurrent `source` vs. `mirror` edits (with stale `overridesFlag`), bounded log eviction and snapshot catchups. | ~2.3 s typecheck, ~7.1 s for 2,000 traces |

## Scope Boundaries

- `lean/FigCraftFormal/DeltaCodec.lean` models the abstract record codec behind PR 1 (`CatchUp::DeltaSnapshot`). It does not mechanically verify Rust serialization, Kahn's topological sort, or `Document` metadata.
- `lean/FigCraftFormal/FormatCodec.lean` models PR 2 (`crates/format/src/compact/`): default-override reversal, self-mirror and 2-cycle rejection, one-hop acyclic mirror resolution, `materializedBudget` monotonicity / encode-decode budget soundness, and save/reload/resave idempotence.
- `lean/FigCraftFormal/StructuralSharing.lean` models PR 3 (`crates/doc`) copy-on-write `Arc` sharing.
- `quint/figcraft_delta_sync.qnt` checks safety invariants under random trace sampling, not exhaustive model checking or temporal liveness.

## Reproduce

```bash
# Lean 4 proofs (requires Lean 4 / lake; zero external packages)
cd lean && lake build

# Quint typecheck and 2,000-trace simulation
npx -y @informalsystems/quint typecheck quint/figcraft_delta_sync.qnt
npx -y @informalsystems/quint run --max-samples=2000 --max-steps=40 --seed=42 \
  --invariant=inv_all quint/figcraft_delta_sync.qnt
```
