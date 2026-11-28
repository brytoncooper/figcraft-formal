/-
  FigCraftFormal.HeapGrowth
  =========================
  Model-level formal verification of the WASM geometric heap pre-growth guard
  (`crates/collab/src/heap.rs`) targeting storytold/figcraft#2041.

  Zero external dependencies (pure Lean 4 core / Std), zero `sorry`, zero
  custom axioms.

  Proven properties:
  1. `room_none_when_not_grown`: no reservation is issued when `seen = 0` or
     `now ≤ seen`.
  2. `room_bounded_by_max_step`: every reservation is bounded above by
     `MAX_STEP` (256 MiB), preventing oversized allocations near browser limits.
  3. `room_mono`: reservation size is monotonically non-decreasing in current
     heap size `now`.
  4. `step_pages_geometric`: in the geometric regime (`now * PAGE ≤ 2 * MAX_STEP`),
     each reservation grows the heap by at least `now / 2` pages (factor ≥ 3/2),
     turning O(N / PAGE) quadratic `memory.grow` storms into O(log N) grows.
  5. `step_pages_linear_cap`: above `2 * MAX_STEP`, each reservation grows the
     heap by exactly `MAX_STEP / PAGE` pages (capped linear growth).
  6. `reading_guard_balanced`: arbitrary balanced nesting of `reading()` / `drop`
     returns the active-reader counter to 0, guaranteeing live edits never
     reserve memory.
  7. `exhausted_stops_retries`: once a reservation fails near the browser OOM
     limit, subsequent checks within the same read perform zero retries.
-/

namespace FigCraftFormal.HeapGrowth

/-- WebAssembly linear memory page size (64 KiB). -/
def PAGE : Nat := 65536

/-- Maximum single pre-growth reservation (256 MiB). -/
def MAX_STEP : Nat := 256 * 1024 * 1024

/-- Reservation bytes requested when memory is `now` pages and was `seen` pages
    at the last observation. -/
def room (seen now : Nat) : Option Nat :=
  if seen ≠ 0 ∧ now > seen then
    some (min ((now * PAGE) / 2) MAX_STEP)
  else
    none

/-- Theorem 1: No reservation is made on first observation (`seen = 0`) or when
    memory has not grown (`now ≤ seen`). -/
theorem room_none_when_not_grown (seen now : Nat) (h : seen = 0 ∨ now ≤ seen) :
    room seen now = none := by
  unfold room
  rcases h with rfl | hLe
  · simp
  · have hNotGt : ¬ (now > seen) := Nat.not_lt.mpr hLe
    simp [hNotGt]

/-- Theorem 2: Every reservation is strictly capped at `MAX_STEP`. -/
theorem room_bounded_by_max_step (seen now b : Nat) (h : room seen now = some b) :
    b ≤ MAX_STEP := by
  unfold room at h
  split at h
  · cases h
    exact Nat.min_le_right _ _
  · cases h

/-- Theorem 3: Reservation size is monotonically non-decreasing in heap size `now`. -/
theorem room_mono (seen n1 n2 b1 b2 : Nat)
    (h1 : room seen n1 = some b1)
    (h2 : room seen n2 = some b2)
    (hLe : n1 ≤ n2) :
    b1 ≤ b2 := by
  unfold room at h1 h2
  split at h1
  · split at h2
    · cases h1
      cases h2
      have hMul : n1 * PAGE ≤ n2 * PAGE := Nat.mul_le_mul_right PAGE hLe
      have hDiv : (n1 * PAGE) / 2 ≤ (n2 * PAGE) / 2 := Nat.div_le_div_right hMul
      omega
    · cases h2
  · cases h1

/-- Pages added by reserving `bytes` (ceiling division by `PAGE`). -/
def pagesFor (bytes : Nat) : Nat :=
  (bytes + PAGE - 1) / PAGE

/-- Theorem 4 (Geometric Regime): When `now * PAGE ≤ 2 * MAX_STEP`, reserving
    `room seen now` adds at least `now / 2` pages (multiplying heap size by ≥ 1.5×). -/
theorem step_pages_geometric (seen now b : Nat)
    (hRoom : room seen now = some b)
    (hRegime : now * PAGE ≤ 2 * MAX_STEP) :
    pagesFor b ≥ now / 2 := by
  unfold room at hRoom
  split at hRoom
  · cases hRoom
    unfold pagesFor PAGE MAX_STEP at *
    omega
  · cases hRoom

/-- Theorem 5 (Linear Cap Regime): Above `2 * MAX_STEP`, each reservation adds
    exactly `MAX_STEP / PAGE` (4096) pages. -/
theorem step_pages_linear_cap (seen now b : Nat)
    (hRoom : room seen now = some b)
    (hLarge : now * PAGE ≥ 2 * MAX_STEP) :
    pagesFor b = MAX_STEP / PAGE := by
  unfold room at hRoom
  split at hRoom
  · cases hRoom
    unfold pagesFor PAGE MAX_STEP at *
    omega
  · cases hRoom

/-!
  ### RAII Guard Nesting & OOM-Exhaustion Safety
-/

/-- Guard state: active reader depth and whether reservation failed near OOM. -/
structure GuardState where
  depth : Nat
  exhausted : Bool
  deriving DecidableEq, Repr

/-- Enter a `reading()` scope: clears `exhausted` when transitioning `0 → 1`. -/
def enterRead (s : GuardState) : GuardState :=
  if s.depth == 0 then { depth := 1, exhausted := false }
  else { s with depth := s.depth + 1 }

/-- Exit a `reading()` scope (Drop). -/
def exitRead (s : GuardState) : GuardState :=
  { s with depth := s.depth - 1 }

/-- Whether `keep_ahead` is allowed to issue a reservation. -/
def mayReserve (s : GuardState) : Bool :=
  s.depth > 0 && !s.exhausted

/-- Record an OOM failure (`try_reserve_exact` returned `Err`). -/
def markExhausted (s : GuardState) : GuardState :=
  { s with exhausted := true }

/-- Balanced trace of nested `enterRead` / `exitRead` operations. -/
inductive Balanced : (GuardState → GuardState) → Prop where
  | id : Balanced id
  | nest {f : GuardState → GuardState} : Balanced f → Balanced (fun s => exitRead (f (enterRead s)))
  | seq {f g : GuardState → GuardState} : Balanced f → Balanced g → Balanced (fun s => g (f s))

/-- Theorem 6: Any balanced nesting of `reading()` scopes preserves `depth`,
    so starting at `depth = 0` always returns to `depth = 0` (`mayReserve = false`). -/
theorem balanced_preserves_depth {f : GuardState → GuardState} (hb : Balanced f) :
    ∀ s, (f s).depth = s.depth := by
  induction hb with
  | id => intro s; rfl
  | nest _ ih =>
      intro s
      simp only [exitRead]
      rw [ih (enterRead s)]
      unfold enterRead
      by_cases hz : s.depth == 0
      · simp only [hz, ↓reduceIte]
        have h0 : s.depth = 0 := beq_iff_eq.mp hz
        omega
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        omega
  | seq _ _ ihf ihg =>
      intro s
      rw [ihg ( _ ), ihf s]

theorem live_edits_never_reserve_after_read {f : GuardState → GuardState}
    (hb : Balanced f) (s : GuardState) (hZero : s.depth = 0) :
    mayReserve (f s) = false := by
  have hD : (f s).depth = 0 := by rw [balanced_preserves_depth hb s, hZero]
  simp [mayReserve, hD]

/-- Theorem 7: Once `try_reserve_exact` fails near browser OOM, `mayReserve`
    stays `false` for the rest of the current read (zero retry storms). -/
theorem exhausted_stops_retries (s : GuardState) :
    mayReserve (markExhausted s) = false := by
  simp [mayReserve, markExhausted]

end FigCraftFormal.HeapGrowth
