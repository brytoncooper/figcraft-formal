import FigCraftFormal.Cost
import FigCraftFormal.DeltaCodec

/-!
# FigCraftFormal.StructuralSharing

Machine-checked observational equivalence, Copy-on-Write (CoW) isolation, O(1) mirror sync
allocation bounds, and three-way merge preservation for `Arc`-shared `SharedPayload` storage.

Models `crates/doc`'s structural sharing design:
- `SharedDoc` stores immutable `SharedPayload` values in an append-only `Pool` (modeling `Arc`
  allocations) and nodes hold integer `PayloadRef` handles (`Arc` pointers).
- `FullDoc` is the naive baseline where every node owns an independent copy of `SharedPayload`.

Theorems proved (zero `sorry`):
1. `cow_edit_payload_equiv`: CoW payload edit on `SharedDoc` materializes identically to editing `FullDoc`.
2. `cow_edit_source_isolation`: Mutating `source`'s payload NEVER mutates any other node (even a mirror
   that previously shared the exact same `PayloadRef`), matching `Arc::make_mut` / immutable `Arc` CoW.
3. `sync_mirror_zero_pool_alloc`: Syncing an unchanged mirror copies only the `PayloadRef` handle
   (0 pool allocations, O(1) payload step cost independent of payload size).
4. `edit_hot_zero_pool_alloc`: Editing a hot field (`transform`, `width`, `height`, `visible`, `name`)
   never allocates or touches `SharedPayload`.
5. `three_way_merge_equiv`: Field-level three-way merge commutes with `materializeDoc`.
-/

namespace FigCraftFormal

abbrev PayloadRef := Nat

/-- A thin node holding an `Arc`-style handle (`payloadRef`) into the immutable payload pool. -/
structure SharedNode where
  id : NodeId
  parent : Option NodeId
  children : List NodeId
  source : Option NodeId
  overrides : List Nat
  hot : HotFields
  payloadRef : PayloadRef
  cold : ColdData
  deriving Repr, DecidableEq

/-- A document with structurally shared immutable payloads (`Arc` pool model). -/
structure SharedDoc where
  pool : List SharedPayload
  nodes : List SharedNode
  deriving Repr, DecidableEq

/-- Default fallback payload (never used for well-formed `SharedDoc`s). -/
def defaultPayload : SharedPayload :=
  { fillsHash := 0, strokesHash := 0, effectsHash := 0, layoutHash := 0, textHash := 0, vectorHash := 0 }

/-- Well-formedness: every node's `payloadRef` points inside `pool`. -/
def SharedDoc.WellFormed (sd : SharedDoc) : Prop :=
  ∀ sn ∈ sd.nodes, sn.payloadRef < sd.pool.length

/-- Resolve a `PayloadRef` in `pool`. -/
def lookupPayload (pool : List SharedPayload) (ref : PayloadRef) : SharedPayload :=
  pool[ref]?.getD defaultPayload

/-- Materialize a `SharedNode` into a naive full `Node`. -/
def materializeNode (pool : List SharedPayload) (sn : SharedNode) : Node :=
  { id := sn.id
    parent := sn.parent
    children := sn.children
    source := sn.source
    overrides := sn.overrides
    hot := sn.hot
    payload := lookupPayload pool sn.payloadRef
    cold := sn.cold }

/-- Materialize a `SharedDoc` into the naive full-copy node list. -/
def materializeDoc (sd : SharedDoc) : List Node :=
  sd.nodes.map (materializeNode sd.pool)

/-- Appending a fresh `Arc` payload to `pool` never invalidates any existing `PayloadRef`. -/
theorem lookupPayload_append_lt (pool : List SharedPayload) (p : SharedPayload) (ref : PayloadRef)
    (h : ref < pool.length) :
    lookupPayload (pool ++ [p]) ref = lookupPayload pool ref := by
  unfold lookupPayload
  rw [List.getElem?_append_left h]

theorem lookupPayload_append_self (pool : List SharedPayload) (p : SharedPayload) :
    lookupPayload (pool ++ [p]) pool.length = p := by
  unfold lookupPayload
  simp

/-! ## 1. Copy-on-Write Payload Edit: Observational Equivalence & Isolation -/

/-- Naive full-copy edit on `List Node`. -/
def editPayloadFull (nodes : List Node) (target : NodeId) (newP : SharedPayload) : List Node :=
  nodes.map (fun n => if n.id == target then { n with payload := newP } else n)

/-- Copy-on-Write edit on `SharedDoc`: allocates one fresh `Arc` (`pool ++ [newP]`) and updates
    ONLY `target`'s `payloadRef`. Cost: 1 pool alloc + 1 step per visited node (in Rust, O(log N)
    via `imbl::OrdMap`, O(1) payload detach, completely independent of instance count `K`). -/
def editPayloadShared (sd : SharedDoc) (target : NodeId) (newP : SharedPayload) : Timed SharedDoc :=
  let newRef := sd.pool.length
  let newPool := sd.pool ++ [newP]
  let newNodes := sd.nodes.map (fun sn => if sn.id == target then { sn with payloadRef := newRef } else sn)
  -- 1 tick for allocating the single CoW Arc payload (never touches any other node's payload).
  Timed.tick 1 { pool := newPool, nodes := newNodes }

/-- CoW edit preserves well-formedness. -/
theorem editPayloadShared_wellFormed (sd : SharedDoc) (target : NodeId) (newP : SharedPayload)
    (hWf : sd.WellFormed) :
    (editPayloadShared sd target newP).val.WellFormed := by
  intro sn hMem
  simp only [editPayloadShared, Timed.tick_val, List.mem_map] at hMem
  rcases hMem with ⟨orig, hOrig, rfl⟩
  simp only [editPayloadShared, Timed.tick_val, List.length_append, List.length_singleton]
  by_cases hEq : orig.id = target
  · simp [hEq]
  · simp [hEq]
    exact Nat.lt_succ_of_lt (hWf orig hOrig)

/-- Observational equivalence: CoW payload edit on `SharedDoc` materializes identically to
    full-copy editing on `FullDoc`. -/
theorem cow_edit_payload_equiv (sd : SharedDoc) (target : NodeId) (newP : SharedPayload)
    (hWf : sd.WellFormed) :
    materializeDoc (editPayloadShared sd target newP).val =
      editPayloadFull (materializeDoc sd) target newP := by
  unfold materializeDoc editPayloadShared editPayloadFull
  simp only [Timed.tick_val, List.map_map]
  apply List.map_congr_left
  intro sn hMem
  have hLt := hWf sn hMem
  simp only [Function.comp_apply, materializeNode]
  by_cases hEq : sn.id == target
  · simp [hEq, lookupPayload_append_self]
  · simp [hEq, lookupPayload_append_lt sd.pool newP sn.payloadRef hLt]

/-- CoW Isolation: editing `srcId`'s payload leaves every other node `sn` (`sn.id ≠ srcId`)
    unchanged in the updated node list AND resolving to its exact original payload (even if `sn`
    previously shared the exact same `payloadRef` as `srcId`). -/
theorem cow_edit_source_isolation (sd : SharedDoc) (srcId : NodeId) (newP : SharedPayload)
    (sn : SharedNode) (hWf : sd.WellFormed) (hMem : sn ∈ sd.nodes) (hNe : sn.id ≠ srcId) :
    sn ∈ (editPayloadShared sd srcId newP).val.nodes ∧
    materializeNode (editPayloadShared sd srcId newP).val.pool sn = materializeNode sd.pool sn := by
  have hLt := hWf sn hMem
  constructor
  · simp only [editPayloadShared, Timed.tick_val, List.mem_map]
    refine ⟨sn, hMem, ?_⟩
    simp [hNe]
  · simp [editPayloadShared, materializeNode, lookupPayload_append_lt sd.pool newP sn.payloadRef hLt]

/-- Step bound: CoW payload detach takes exactly 1 payload step, completely independent of how many
    other instances share `source`'s payload. -/
theorem cow_edit_payload_steps (sd : SharedDoc) (target : NodeId) (newP : SharedPayload) :
    (editPayloadShared sd target newP).steps = 1 := rfl

/-! ## 2. Hot-Field Edit & O(1) Mirror Sync -/

def editHotFull (nodes : List Node) (target : NodeId) (newHot : HotFields) : List Node :=
  nodes.map (fun n => if n.id == target then { n with hot := newHot } else n)

def editHotShared (sd : SharedDoc) (target : NodeId) (newHot : HotFields) : Timed SharedDoc :=
  Timed.tick 1 {
    pool := sd.pool
    nodes := sd.nodes.map (fun sn => if sn.id == target then { sn with hot := newHot } else sn)
  }

/-- Editing a hot field (`transform`, `width`, `height`, `visible`, `name`) allocates 0 payloads
    and materializes identically to `editHotFull`. -/
theorem edit_hot_zero_pool_alloc (sd : SharedDoc) (target : NodeId) (newHot : HotFields) :
    (editHotShared sd target newHot).val.pool = sd.pool ∧
    materializeDoc (editHotShared sd target newHot).val = editHotFull (materializeDoc sd) target newHot := by
  refine ⟨rfl, ?_⟩
  unfold materializeDoc editHotShared editHotFull
  simp only [Timed.tick_val, List.map_map]
  apply List.map_congr_left
  intro sn _
  simp only [Function.comp_apply, materializeNode]
  by_cases hEq : sn.id == target <;> simp [hEq]

/-- Sync an unchanged mirror to adopt `srcRef` (`Arc::clone` of `source`'s payload handle). -/
def syncMirrorRef (sd : SharedDoc) (mirrorId : NodeId) (srcRef : PayloadRef) : Timed SharedDoc :=
  -- 1 tick: pointer refcount bump, zero payload cloning regardless of vector/text size.
  Timed.tick 1 {
    pool := sd.pool
    nodes := sd.nodes.map (fun sn => if sn.id == mirrorId then { sn with payloadRef := srcRef } else sn)
  }

theorem sync_mirror_zero_pool_alloc (sd : SharedDoc) (mirrorId : NodeId) (srcRef : PayloadRef) :
    (syncMirrorRef sd mirrorId srcRef).val.pool = sd.pool ∧
    (syncMirrorRef sd mirrorId srcRef).steps = 1 :=
  ⟨rfl, rfl⟩

/-! ## 3. Three-Way Merge Preservation Under Structural Sharing -/

/-- Standard field-level three-way merge (`crates/collab/src/merge.rs`):
    - if both sides match `base`, keep `base`
    - if only one side changed, take that side
    - if both sides changed to the same value, take it
    - if both sides changed to different values, report conflict. -/
inductive MergeResult (α : Type) where
  | merged (v : α)
  | conflict (a b : α)
  deriving Repr, DecidableEq

def merge3 {α : Type} [DecidableEq α] (base a b : α) : MergeResult α :=
  if a == b then MergeResult.merged a
  else if a == base then MergeResult.merged b
  else if b == base then MergeResult.merged a
  else MergeResult.conflict a b

/-- Pointer-equality fast path for `Arc`-shared `PayloadRef`s on a shared pool:
    when `refA == refB`, we avoid deep value equality; otherwise we compare resolved values. -/
def merge3Shared (pool : List SharedPayload) (refBase refA refB : PayloadRef) :
    Timed (MergeResult SharedPayload) :=
  if refA == refB then
    -- O(1) Arc::ptr_eq fast path!
    Timed.tick 1 (MergeResult.merged (lookupPayload pool refA))
  else if refA == refBase then
    Timed.tick 1 (MergeResult.merged (lookupPayload pool refB))
  else if refB == refBase then
    Timed.tick 1 (MergeResult.merged (lookupPayload pool refA))
  else
    Timed.tick 3 (merge3 (lookupPayload pool refBase) (lookupPayload pool refA) (lookupPayload pool refB))

/-- Three-way merge with `Arc::ptr_eq` fast path produces the EXACT same merged value or conflict
    as naive full-value three-way merge, in at most 3 steps. -/
theorem three_way_merge_equiv (pool : List SharedPayload) (refBase refA refB : PayloadRef) :
    (merge3Shared pool refBase refA refB).val =
      merge3 (lookupPayload pool refBase) (lookupPayload pool refA) (lookupPayload pool refB) ∧
    (merge3Shared pool refBase refA refB).steps ≤ 3 := by
  unfold merge3Shared merge3
  by_cases hAB : refA = refB
  · subst hAB; simp
  · by_cases hA : refA = refBase
    · subst hA
      have hne : (refA == refB) = false := by simp [hAB]
      simp only [hne, beq_self_eq_true, ↓reduceIte]
      by_cases hv : lookupPayload pool refA = lookupPayload pool refB <;> simp [hv]
    · by_cases hB : refB = refBase
      · subst hB
        have hneAB : (refA == refB) = false := by simp [hAB]
        simp only [hneAB, beq_self_eq_true, ↓reduceIte]
        by_cases hv : lookupPayload pool refA = lookupPayload pool refB <;> simp [hv]
      · simp [hAB, hA, hB]

end FigCraftFormal
