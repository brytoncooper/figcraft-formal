import FigCraftFormal.Cost

/-!
# FigCraftFormal.DeltaCodec

Machine-checked correctness, hostile-input safety, and exact worst-case step bounds for
FigCraft's value-checked mirror & subtree delta encoding (#1819, #2041).

Key guarantees proved with zero `sorry`:
1. `roundtrip_exact`: For ANY document with distinct node IDs (even unsorted, cyclic `source`
   chains, dangling `source` IDs, or completely stale/empty `overrides`), `decode (encode d) B = ok d`.
2. `roundtrip_ignores_stale_overrides`: Directly addresses the real-file bug in #1819 (3,691
   mirrored layers differing from `source` with empty `overrides`): encoding compares values,
   never trusting the `overrides` flag.
3. `encodeRecords_step_bound`: Encoding costs at most `4 * d.length` steps.
4. `decodeRecords_step_bound`: Decoding ANY payload (including adversarial inputs) costs at most
   `2 * recs.length + 1` steps and produces at most `budget` nodes.
5. `expandSubtrees_step_bound` & `expandSubtrees_node_cap`: Subtree recipe decoding is immune to
   exponential / linear mirror-expansion bombs: even a 1-record payload claiming 10⁹ nodes
   terminates in at most `recs.length + 2 * budget + 1` steps and emits at most `budget` nodes.
-/

namespace FigCraftFormal

abbrev NodeId := Nat

structure HotFields where
  name : Nat
  x : Int
  y : Int
  w : Nat
  h : Nat
  visible : Bool
  deriving Repr, DecidableEq

/-- Heavy, structurally shareable property groups (fills, strokes, effects, layout, text, vector). -/
structure SharedPayload where
  fillsHash : Nat
  strokesHash : Nat
  effectsHash : Nat
  layoutHash : Nat
  textHash : Nat
  vectorHash : Nat
  deriving Repr, DecidableEq

/-- Rare metadata (annotations, dev resources, code links, measurements, plugin data, board). -/
structure ColdData where
  annotationsHash : Nat
  pluginDataHash : Nat
  deriving Repr, DecidableEq

/-- Faithful pure model of `figcraft_doc::Node`. -/
structure Node where
  id : NodeId
  parent : Option NodeId
  children : List NodeId
  source : Option NodeId
  /-- Deliberately allowed to be stale, empty, or inconsistent with actual field diffs (#1819). -/
  overrides : List Nat
  hot : HotFields
  payload : SharedPayload
  cold : ColdData
  deriving Repr, DecidableEq

/-- Wire/disk delta record. -/
inductive WireRecord where
  | full (n : Node)
  | mirror
      (id : NodeId)
      (parent : Option NodeId)
      (children : List NodeId)
      (source : NodeId)
      (overrides : List Nat)
      (hotDelta : Option HotFields)
      (payloadDelta : Option SharedPayload)
      (coldDelta : Option ColdData)
  deriving Repr, DecidableEq

inductive DecodeError where
  | budgetExceeded
  | duplicateId (id : NodeId)
  | missingSource (src : NodeId)
  deriving Repr, DecidableEq

/-- Pure functional environment mapping already-seen `NodeId`s to their materialized `Node`. -/
abbrev Env := NodeId → Option Node

def Env.empty : Env := fun _ => none

def Env.insert (env : Env) (n : Node) : Env :=
  fun k => if k == n.id then some n else env k

@[simp] theorem Env.insert_self (env : Env) (n : Node) :
    (env.insert n) n.id = some n := by
  simp [Env.insert]

theorem Env.insert_ne (env : Env) (n : Node) (k : NodeId) (h : k ≠ n.id) :
    (env.insert n) k = env k := by
  simp [Env.insert, h]

/-! ## 1. Value-Checked Per-Node Delta Encoding -/

/-- Encode one node against `seen`, comparing actual field values rather than trusting `overrides`. -/
def encodeOne (seen : Env) (n : Node) : Timed WireRecord :=
  match n.source with
  | some srcId =>
    match seen srcId with
    | some src =>
      let hotDelta     := if n.hot == src.hot then none else some n.hot
      let payloadDelta := if n.payload == src.payload then none else some n.payload
      let coldDelta    := if n.cold == src.cold then none else some n.cold
      -- 1 tick: source lookup, 3 ticks: hot/payload/cold value comparison (O(1) via Arc::ptr_eq in Rust)
      Timed.tick 4 (WireRecord.mirror n.id n.parent n.children srcId n.overrides hotDelta payloadDelta coldDelta)
    | none =>
      -- Unresolved / forward / cyclic source: fall back safely to full encoding.
      Timed.tick 2 (WireRecord.full n)
  | none =>
    Timed.tick 1 (WireRecord.full n)

theorem encodeOne_steps_le (seen : Env) (n : Node) : (encodeOne seen n).steps ≤ 4 := by
  unfold encodeOne
  split
  · split <;> simp
  · simp

def encodeRecordsAux (seen : Env) : List Node → Timed (List WireRecord)
  | [] => Timed.pure []
  | n :: ns =>
    let r1 := encodeOne seen n
    let r2 := encodeRecordsAux (seen.insert n) ns
    ⟨r1.val :: r2.val, r1.steps + r2.steps⟩

def encodeRecords (nodes : List Node) : Timed (List WireRecord) :=
  encodeRecordsAux Env.empty nodes

theorem encodeRecordsAux_steps_le (seen : Env) (nodes : List Node) :
    (encodeRecordsAux seen nodes).steps ≤ 4 * nodes.length := by
  induction nodes generalizing seen with
  | nil => simp [encodeRecordsAux]
  | cons n ns ih =>
    simp only [encodeRecordsAux, List.length_cons]
    have h1 := encodeOne_steps_le seen n
    have h2 := ih (seen.insert n)
    omega

/-- Exact worst-case step bound for encoding: strictly ≤ 4 steps per node. -/
theorem encodeRecords_step_bound (nodes : List Node) :
    (encodeRecords nodes).steps ≤ 4 * nodes.length :=
  encodeRecordsAux_steps_le Env.empty nodes

/-! ## 2. Budgeted Acyclic Single-Pass Decoder -/

/-- Reconstruct a mirrored node from its resolved `src` and optional group deltas. -/
def materializeMirror (id : NodeId) (parent : Option NodeId) (children : List NodeId)
    (srcId : NodeId) (overrides : List Nat)
    (dHot : Option HotFields) (dPayload : Option SharedPayload) (dCold : Option ColdData)
    (src : Node) : Node :=
  { id := id
    parent := parent
    children := children
    source := some srcId
    overrides := overrides
    hot := dHot.getD src.hot
    payload := dPayload.getD src.payload
    cold := dCold.getD src.cold }

/-- Decode a stream of `WireRecord`s with a strict node budget `budget`. -/
def decodeRecordsAux (env : Env) : List WireRecord → Nat → Timed (Except DecodeError (List Node))
  | [], _ => Timed.tick 1 (Except.ok [])
  | _ :: _, 0 => Timed.tick 1 (Except.error DecodeError.budgetExceeded)
  | r :: rs, b + 1 =>
    match r with
    | WireRecord.full n =>
      match env n.id with
      | some _ => Timed.tick 2 (Except.error (DecodeError.duplicateId n.id))
      | none =>
        let rest := decodeRecordsAux (env.insert n) rs b
        ⟨rest.val.map (n :: ·), 2 + rest.steps⟩
    | WireRecord.mirror id parent children srcId overrides dHot dPayload dCold =>
      match env id with
      | some _ => Timed.tick 2 (Except.error (DecodeError.duplicateId id))
      | none =>
        match env srcId with
        | none => Timed.tick 2 (Except.error (DecodeError.missingSource srcId))
        | some src =>
          let n := materializeMirror id parent children srcId overrides dHot dPayload dCold src
          let rest := decodeRecordsAux (env.insert n) rs b
          ⟨rest.val.map (n :: ·), 2 + rest.steps⟩

def decodeRecords (recs : List WireRecord) (budget : Nat) : Timed (Except DecodeError (List Node)) :=
  decodeRecordsAux Env.empty recs budget

/-- Exact worst-case step bound for decoding ANY payload (including adversarial inputs):
    strictly ≤ 2 * recs.length + 1 steps. -/
theorem decodeRecordsAux_step_bound (env : Env) (recs : List WireRecord) (budget : Nat) :
    (decodeRecordsAux env recs budget).steps ≤ 2 * recs.length + 1 := by
  induction recs generalizing env budget with
  | nil => simp [decodeRecordsAux]
  | cons r rs ih =>
    cases budget with
    | zero => simp [decodeRecordsAux]
    | succ b =>
      simp only [decodeRecordsAux, List.length_cons]
      split
      · rename_i n
        split
        · simp; omega
        · have h := ih (env.insert n) b
          dsimp only
          omega
      · rename_i id parent children srcId overrides dHot dPayload dCold
        split
        · simp; omega
        · split
          · simp; omega
          · rename_i src _
            have h := ih (env.insert (materializeMirror id parent children srcId overrides dHot dPayload dCold src)) b
            dsimp only
            omega

theorem decodeRecords_step_bound (recs : List WireRecord) (budget : Nat) :
    (decodeRecords recs budget).steps ≤ 2 * recs.length + 1 :=
  decodeRecordsAux_step_bound Env.empty recs budget

/-- Budget safety: decoding never produces more than `budget` nodes. -/
theorem decodeRecordsAux_budget_bound (env : Env) (recs : List WireRecord) (budget : Nat) (out : List Node) :
    (decodeRecordsAux env recs budget).val = Except.ok out → out.length ≤ budget := by
  induction recs generalizing env budget out with
  | nil =>
    intro h
    simp [decodeRecordsAux] at h
    subst h
    simp
  | cons r rs ih =>
    cases budget with
    | zero =>
      intro h
      simp [decodeRecordsAux] at h
    | succ b =>
      intro h
      simp only [decodeRecordsAux] at h
      split at h
      · rename_i n
        split at h
        · simp at h
        · dsimp only [Except.map] at h
          split at h
          · simp at h
          · rename_i tail hrest
            injection h with hout
            subst hout
            have hlen := ih (env.insert n) b tail hrest
            simp; omega
      · rename_i id parent children srcId overrides dHot dPayload dCold
        split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i src _
            dsimp only [Except.map] at h
            split at h
            · simp at h
            · rename_i tail hrest
              injection h with hout
              subst hout
              have hlen := ih (env.insert (materializeMirror id parent children srcId overrides dHot dPayload dCold src)) b tail hrest
              simp; omega

theorem decodeRecords_budget_bound (recs : List WireRecord) (budget : Nat) (out : List Node) :
    (decodeRecords recs budget).val = Except.ok out → out.length ≤ budget :=
  decodeRecordsAux_budget_bound Env.empty recs budget out

/-! ## 3. Exact Lossless Round-Trip Bijection (Even With Stale `overrides` & Cycles!) -/

/-- Freshness predicate: every node in `nodes` has an ID not yet in `env`, and all IDs in `nodes` are distinct. -/
def FreshIds (env : Env) : List Node → Prop
  | [] => True
  | n :: ns => env n.id = none ∧ FreshIds (env.insert n) ns

/-- Helper: value-checked delta reconstruction recovers `n` identically. -/
private theorem reconstruct_eq (n src : Node) (srcId : NodeId) (hsrc : n.source = some srcId) :
    materializeMirror n.id n.parent n.children srcId n.overrides
      (if n.hot == src.hot then none else some n.hot)
      (if n.payload == src.payload then none else some n.payload)
      (if n.cold == src.cold then none else some n.cold)
      src = n := by
  unfold materializeMirror
  have hHot : (if n.hot == src.hot then none else some n.hot).getD src.hot = n.hot := by
    by_cases h : n.hot = src.hot <;> simp [h]
  have hPay : (if n.payload == src.payload then none else some n.payload).getD src.payload = n.payload := by
    by_cases h : n.payload = src.payload <;> simp [h]
  have hCold : (if n.cold == src.cold then none else some n.cold).getD src.cold = n.cold := by
    by_cases h : n.cold = src.cold <;> simp [h]
  cases n
  simp_all

theorem roundtripAux_exact (env : Env) (nodes : List Node) (budget : Nat)
    (hFresh : FreshIds env nodes) (hBudget : nodes.length ≤ budget) :
    (decodeRecordsAux env (encodeRecordsAux env nodes).val budget).val = Except.ok nodes := by
  induction nodes generalizing env budget with
  | nil =>
    simp [encodeRecordsAux, decodeRecordsAux]
  | cons n ns ih =>
    rcases hFresh with ⟨hNotSeen, hFreshTail⟩
    cases budget with
    | zero => simp at hBudget
    | succ b =>
      have hb : ns.length ≤ b := by simp at hBudget; omega
      have hTail := ih (env.insert n) b hFreshTail hb
      simp only [encodeRecordsAux]
      unfold encodeOne
      cases hSrcField : n.source with
      | none =>
        simp only [Timed.tick_val, decodeRecordsAux, hNotSeen, hTail, Except.map]
      | some srcId =>
        cases hSeenSrc : env srcId with
        | none =>
          simp only [hSeenSrc, Timed.tick_val, decodeRecordsAux, hNotSeen, hTail, Except.map]
        | some src =>
          simp only [Timed.tick_val, decodeRecordsAux, hNotSeen, hSeenSrc]
          have hRec := reconstruct_eq n src srcId hSrcField
          rw [hRec, hTail]
          rfl

/-- Main correctness theorem: ANY list of distinct-ID nodes (even unsorted, with `source` cycles,
    dangling `source` IDs, or completely wrong/empty `overrides`) round-trips bit-identically. -/
theorem roundtrip_exact (nodes : List Node) (budget : Nat)
    (hFresh : FreshIds Env.empty nodes) (hBudget : nodes.length ≤ budget) :
    (decodeRecords (encodeRecords nodes).val budget).val = Except.ok nodes :=
  roundtripAux_exact Env.empty nodes budget hFresh hBudget

/-- Directly models the #1819 real-file bug (3,691 layers with differing text & empty `overrides`):
    wiping or arbitrarily corrupting `overrides` on every node still preserves exact round-trip. -/
def corruptOverrides (f : Node → List Nat) (nodes : List Node) : List Node :=
  nodes.map (fun n => { n with overrides := f n })

private theorem freshIds_congr (e1 e2 : Env) (xs : List Node)
    (heq : ∀ k, e1 k = none ↔ e2 k = none) (h : FreshIds e1 xs) : FreshIds e2 xs := by
  induction xs generalizing e1 e2 with
  | nil => trivial
  | cons x xs' ihx =>
    rcases h with ⟨hx1, hx2⟩
    refine ⟨(heq x.id).mp hx1, ihx (e1.insert x) (e2.insert x) ?_ hx2⟩
    intro k
    by_cases hk : k = x.id
    · simp [Env.insert, hk]
    · simp [Env.insert, hk, heq k]

private theorem freshIds_corruptOverrides (env : Env) (f : Node → List Nat) (nodes : List Node) :
    FreshIds env nodes → FreshIds env (corruptOverrides f nodes) := by
  induction nodes generalizing env with
  | nil => intro _; trivial
  | cons n ns ih =>
    intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hEnvEq : ∀ k, (env.insert n) k = none ↔ (env.insert { n with overrides := f n }) k = none := by
      intro k
      by_cases hk : k = n.id <;> simp [Env.insert, hk]
    exact ih (env.insert { n with overrides := f n }) (freshIds_congr (env.insert n) (env.insert { n with overrides := f n }) ns hEnvEq h2)

theorem roundtrip_ignores_stale_overrides (f : Node → List Nat) (nodes : List Node) (budget : Nat)
    (hFresh : FreshIds Env.empty nodes) (hBudget : nodes.length ≤ budget) :
    (decodeRecords (encodeRecords (corruptOverrides f nodes)).val budget).val =
      Except.ok (corruptOverrides f nodes) := by
  apply roundtrip_exact
  · exact freshIds_corruptOverrides Env.empty f nodes hFresh
  · simp [corruptOverrides]; exact hBudget

/-! ## 4. Subtree-Recipe Expansion-Bomb Immunity & Exact Step Bound -/

/-- One entry inside a compact `SubtreeRecipe`: maps a source node to a new instance node ID
    with optional sparse deltas (identical nodes have all three deltas `none`). -/
structure SubtreeEntry where
  id : NodeId
  parent : Option NodeId
  children : List NodeId
  source : NodeId
  overrides : List Nat
  hotDelta : Option HotFields
  payloadDelta : Option SharedPayload
  coldDelta : Option ColdData
  deriving Repr, DecidableEq

/-- A compact subtree instantiation recipe (1 recipe can represent an entire 4,892-layer Table instance). -/
inductive SubtreeRecord where
  | full (n : Node)
  | subtree (entries : List SubtreeEntry)
  deriving Repr, DecidableEq

/-- Expand a single recipe's entry strip while strictly decrementing the shared node budget `rem`. -/
def expandEntries (env : Env) : List SubtreeEntry → Nat → Timed (Except DecodeError (List Node × Env × Nat))
  | [], rem => Timed.pure (Except.ok ([], env, rem))
  | _ :: _, 0 => Timed.tick 1 (Except.error DecodeError.budgetExceeded)
  | e :: es, b + 1 =>
    match env e.id with
    | some _ => Timed.tick 2 (Except.error (DecodeError.duplicateId e.id))
    | none =>
      match env e.source with
      | none => Timed.tick 2 (Except.error (DecodeError.missingSource e.source))
      | some src =>
        let n := materializeMirror e.id e.parent e.children e.source e.overrides e.hotDelta e.payloadDelta e.coldDelta src
        let rest := expandEntries (env.insert n) es b
        ⟨rest.val.map (fun (ns, env', rem') => (n :: ns, env', rem')), 2 + rest.steps⟩

/-- Key invariant on `expandEntries`:
    - `steps ≤ 2 * rem + 1` ALWAYS (even on error / budget exhaustion!).
    - On success: `ns.length + rem' = rem` AND `steps + 2 * rem' ≤ 2 * rem`. -/
theorem expandEntries_bounds (env : Env) (es : List SubtreeEntry) (rem : Nat) :
    (expandEntries env es rem).steps ≤ 2 * rem + 1 ∧
    (∀ ns env' rem', (expandEntries env es rem).val = Except.ok (ns, env', rem') →
      ns.length + rem' = rem ∧ (expandEntries env es rem).steps + 2 * rem' ≤ 2 * rem) := by
  induction es generalizing env rem with
  | nil =>
    refine ⟨by simp [expandEntries], ?_⟩
    intro ns env' rem' h
    simp [expandEntries] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [expandEntries]
  | cons e es' ih =>
    cases rem with
    | zero =>
      refine ⟨by simp [expandEntries], ?_⟩
      intro ns env' rem' h
      simp [expandEntries] at h
    | succ b =>
      simp only [expandEntries]
      split
      · refine ⟨by simp; omega, ?_⟩
        intro ns env' rem' h
        simp at h
      · split
        · refine ⟨by simp; omega, ?_⟩
          intro ns env' rem' h
          simp at h
        · rename_i src _
          have ⟨hStep, hOk⟩ := ih (env.insert (materializeMirror e.id e.parent e.children e.source e.overrides e.hotDelta e.payloadDelta e.coldDelta src)) b
          refine ⟨by dsimp only; omega, ?_⟩
          intro ns env' rem' h
          dsimp only [Except.map] at h
          split at h
          · simp at h
          · rename_i triple hrest
            rcases triple with ⟨tail, env2, rem2⟩
            injection h with hEq
            injection hEq with hNs hRestEq
            injection hRestEq with hEnvEq hRemEq
            subst hNs hEnvEq hRemEq
            have ⟨hLen, hRemStep⟩ := hOk tail env2 rem2 hrest
            refine ⟨by simp; omega, by dsimp only; omega⟩

/-- Expand a stream of `SubtreeRecord`s with global budget `budget`. -/
def expandSubtreesAux (env : Env) : List SubtreeRecord → Nat → Timed (Except DecodeError (List Node))
  | [], _ => Timed.tick 1 (Except.ok [])
  | r :: rs, rem =>
    match r with
    | SubtreeRecord.full n =>
      match rem with
      | 0 => Timed.tick 1 (Except.error DecodeError.budgetExceeded)
      | b + 1 =>
        match env n.id with
        | some _ => Timed.tick 2 (Except.error (DecodeError.duplicateId n.id))
        | none =>
          let rest := expandSubtreesAux (env.insert n) rs b
          ⟨rest.val.map (n :: ·), 2 + rest.steps⟩
    | SubtreeRecord.subtree entries =>
      let exp := expandEntries env entries rem
      match exp.val with
      | Except.error e => ⟨Except.error e, 1 + exp.steps⟩
      | Except.ok (ns, env', rem') =>
        let rest := expandSubtreesAux env' rs rem'
        ⟨rest.val.map (ns ++ ·), 1 + exp.steps + rest.steps⟩

def expandSubtrees (recs : List SubtreeRecord) (budget : Nat) : Timed (Except DecodeError (List Node)) :=
  expandSubtreesAux Env.empty recs budget

/-- Expansion-bomb step bound: even if a malicious payload puts 10⁹ entries inside a single
    `SubtreeRecord.subtree`, decoding ALWAYS terminates in at most `recs.length + 2 * budget + 1` steps! -/
theorem expandSubtreesAux_step_bound (env : Env) (recs : List SubtreeRecord) (rem : Nat) :
    (expandSubtreesAux env recs rem).steps ≤ recs.length + 2 * rem + 1 := by
  induction recs generalizing env rem with
  | nil => simp [expandSubtreesAux]
  | cons r rs ih =>
    simp only [expandSubtreesAux, List.length_cons]
    split
    · rename_i n
      split
      · simp
      · rename_i b
        split
        · simp; omega
        · have h := ih (env.insert n) b
          dsimp only
          omega
    · rename_i entries
      have ⟨hStep, hOk⟩ := expandEntries_bounds env entries rem
      split
      · dsimp only; omega
      · rename_i ns env' rem' hexp
        have ⟨_, hRemStep⟩ := hOk ns env' rem' hexp
        have hRest := ih env' rem'
        dsimp only
        omega

theorem expandSubtrees_step_bound (recs : List SubtreeRecord) (budget : Nat) :
    (expandSubtrees recs budget).steps ≤ recs.length + 2 * budget + 1 :=
  expandSubtreesAux_step_bound Env.empty recs budget

/-- Expansion-bomb node cap: decoding NEVER allocates more than `budget` nodes. -/
theorem expandSubtreesAux_node_cap (env : Env) (recs : List SubtreeRecord) (rem : Nat) (out : List Node) :
    (expandSubtreesAux env recs rem).val = Except.ok out → out.length ≤ rem := by
  induction recs generalizing env rem out with
  | nil =>
    intro h
    simp [expandSubtreesAux] at h
    subst h
    simp
  | cons r rs ih =>
    intro h
    simp only [expandSubtreesAux] at h
    split at h
    · rename_i n
      split at h
      · simp at h
      · rename_i b
        split at h
        · simp at h
        · dsimp only [Except.map] at h
          split at h
          · simp at h
          · rename_i tail hrest
            injection h with hout
            subst hout
            have hlen := ih (env.insert n) b tail hrest
            simp; omega
    · rename_i entries
      have ⟨_, hOk⟩ := expandEntries_bounds env entries rem
      split at h
      · simp at h
      · rename_i ns env' rem' hexp
        dsimp only [Except.map] at h
        split at h
        · simp at h
        · rename_i tail hrest
          injection h with hout
          subst hout
          have ⟨hLen1, _⟩ := hOk ns env' rem' hexp
          have hLen2 := ih env' rem' tail hrest
          simp [List.length_append]
          omega

theorem expandSubtrees_node_cap (recs : List SubtreeRecord) (budget : Nat) (out : List Node) :
    (expandSubtrees recs budget).val = Except.ok out → out.length ≤ budget :=
  expandSubtreesAux_node_cap Env.empty recs budget out

end FigCraftFormal
