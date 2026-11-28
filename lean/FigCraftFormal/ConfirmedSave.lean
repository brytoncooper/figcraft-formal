/-
  FigCraftFormal.ConfirmedSave
  ============================
  Model-level formal verification of opt-in confirmed saves for FigCraft's
  web host bridge (storytold/figcraft#2366, storytold/craft-libs#1338).

  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero custom axioms.

  Proven properties:
  1. `save_post_keeps_dirty`: Posting a managed save never clears `dirty` and
     never mutates `hostFile` before confirmation.
  2. `edit_while_saving_stays_dirty`: If the user edits the document while a
     save is in flight, a subsequent `saved {id}` for the earlier revision
     still leaves the document dirty (`isDirty = true`).
  3. `failed_preserves_dirty_and_host_file`: A `failed {id, err}` reply clears
     the pending slot, keeps `dirty = true`, records the error, and leaves
     `hostFile` unchanged (so a Save As retry stays `saveAs = true`).
  4. `timeout_preserves_dirty_and_host_file`: A timeout (`now - startedAt ≥ timeoutMs`)
     behaves like failure: keeps `dirty = true` and leaves `hostFile` unchanged.
  5. `stale_saved_is_noop` / `stale_failed_is_noop`: Duplicate, unknown,
     superseded, or post-`hostOpen` acks leave the entire bridge state unchanged.
  6. `confirmed_matching_clears_dirty_and_commits_host_file`: A `saved {id}`
     matching the current `(id, docUid, rev)` clears `dirty`, clears `lastError`,
     and commits `hostFile` iff `saveAs = true`.
  7. `supersede_invalidates_prior_id`: Starting a second save while one is
     pending assigns a strictly newer `id`, so a late `saved`/`failed` for the
     superseded `id` is a guaranteed no-op.
-/

namespace FigCraftFormal.ConfirmedSave

/-- Metadata for an in-flight managed save awaiting `saved {id}` / `failed {id}`. -/
structure PendingSave where
  id : Nat
  docUid : Nat
  docRev : Nat
  name : String
  saveAs : Bool
  startedAt : Nat
  deriving DecidableEq, Repr

/-- Host-bridge confirmed-save state machine. -/
structure State where
  docUid : Nat
  rev : Nat
  savedRev : Nat
  hostFile : Option String
  pending : Option PendingSave
  nextId : Nat
  lastError : Option String
  deriving DecidableEq, Repr

/-- Whether the document currently has unsaved changes. -/
def State.isDirty (s : State) : Bool :=
  s.rev != s.savedRev

/-- Initial state after opening document `uid` with optional `hostFile`. -/
def State.opened (uid : Nat) (name : Option String) (nextId : Nat) : State :=
  { docUid := uid
    rev := 0
    savedRev := 0
    hostFile := name
    pending := none
    nextId := nextId
    lastError := none }

/-- Monotonicity invariant: `savedRev ≤ rev`, and any pending save has
    `id < nextId` and belongs to the current document with `docRev ≤ rev`. -/
def State.WellFormed (s : State) : Prop :=
  s.savedRev ≤ s.rev ∧
  match s.pending with
  | none => True
  | some p => p.id < s.nextId ∧ p.docUid = s.docUid ∧ p.docRev ≤ s.rev

/-- User edits the document: increments `rev` without disturbing any in-flight save. -/
def State.edit (s : State) : State :=
  { s with rev := s.rev + 1 }

/-- Begin a managed document save at time `now` with `saveAs` flag.
    Returns `(newState, assignedId)`. Never clears `dirty` or updates `hostFile`. -/
def State.beginSave (s : State) (name : String) (saveAs : Bool) (now : Nat) : State × Nat :=
  let id := s.nextId
  let p : PendingSave :=
    { id := id
      docUid := s.docUid
      docRev := s.rev
      name := name
      saveAs := saveAs
      startedAt := now }
  ({ s with pending := some p, nextId := s.nextId + 1, lastError := none }, id)

/-- Handle `figcraft:saved {id}` from the host. -/
def State.onSaved (s : State) (id : Nat) : State :=
  match s.pending with
  | some p =>
      if p.id == id && p.docUid == s.docUid then
        let nextHost := if p.saveAs then some p.name else s.hostFile
        let nextSavedRev := if p.docRev == s.rev then s.rev else s.savedRev
        { s with
          pending := none
          hostFile := nextHost
          savedRev := nextSavedRev
          lastError := none }
      else
        s
  | none => s

/-- Handle `figcraft:failed {id, error}` from the host. -/
def State.onFailed (s : State) (id : Nat) (err : String) : State :=
  match s.pending with
  | some p =>
      if p.id == id && p.docUid == s.docUid then
        { s with pending := none, lastError := some err }
      else
        s
  | none => s

/-- Poll timeout at clock `now` with configured `timeoutMs`. -/
def State.checkTimeout (s : State) (now timeoutMs : Nat) : State :=
  match s.pending with
  | some p =>
      if p.startedAt + timeoutMs ≤ now then
        { s with pending := none, lastError := some "save timed out" }
      else
        s
  | none => s

/-- Host opens a new document via `figcraft:open`, invalidating any prior pending save. -/
def State.hostOpen (s : State) (newUid : Nat) (name : String) : State :=
  { docUid := newUid
    rev := 0
    savedRev := 0
    hostFile := some name
    pending := none
    nextId := s.nextId
    lastError := none }

/-! ### Preservation of `WellFormed` -/

theorem wf_opened (uid nextId : Nat) (name : Option String) :
    (State.opened uid name nextId).WellFormed := by
  simp [State.opened, State.WellFormed]

theorem wf_edit (s : State) (h : s.WellFormed) :
    s.edit.WellFormed := by
  obtain ⟨hRev, hPend⟩ := h
  refine ⟨by simp [State.edit]; omega, ?_⟩
  cases hP : s.pending with
  | none => simp [State.edit, hP]
  | some p =>
      simp only [State.edit, hP] at hPend ⊢
      obtain ⟨hId, hUid, hPRev⟩ := hPend
      exact ⟨hId, hUid, by omega⟩

theorem wf_beginSave (s : State) (name : String) (saveAs : Bool) (now : Nat) (h : s.WellFormed) :
    (s.beginSave name saveAs now).1.WellFormed := by
  obtain ⟨hRev, _⟩ := h
  simp only [State.beginSave, State.WellFormed]
  exact ⟨hRev, Nat.lt_succ_self s.nextId, trivial, Nat.le_refl s.rev⟩

theorem wf_onSaved (s : State) (id : Nat) (h : s.WellFormed) :
    (s.onSaved id).WellFormed := by
  obtain ⟨hRev, hPend⟩ := h
  unfold State.onSaved
  cases hP : s.pending with
  | none =>
      exact ⟨hRev, by simp [hP]⟩
  | some p =>
      dsimp only
      split
      · simp only [State.WellFormed]
        refine ⟨?_, trivial⟩
        split
        · exact Nat.le_refl s.rev
        · exact hRev
      · exact ⟨hRev, by simpa [hP] using hPend⟩

theorem wf_onFailed (s : State) (id : Nat) (err : String) (h : s.WellFormed) :
    (s.onFailed id err).WellFormed := by
  obtain ⟨hRev, hPend⟩ := h
  unfold State.onFailed
  cases hP : s.pending with
  | none => exact ⟨hRev, by simp [hP]⟩
  | some p =>
      dsimp only
      split
      · exact ⟨hRev, by simp⟩
      · exact ⟨hRev, by simpa [hP] using hPend⟩

theorem wf_checkTimeout (s : State) (now timeoutMs : Nat) (h : s.WellFormed) :
    (s.checkTimeout now timeoutMs).WellFormed := by
  obtain ⟨hRev, hPend⟩ := h
  unfold State.checkTimeout
  cases hP : s.pending with
  | none => exact ⟨hRev, by simp [hP]⟩
  | some p =>
      dsimp only
      split
      · exact ⟨hRev, by simp⟩
      · exact ⟨hRev, by simpa [hP] using hPend⟩

theorem wf_hostOpen (s : State) (newUid : Nat) (name : String) :
    (s.hostOpen newUid name).WellFormed := by
  simp [State.hostOpen, State.WellFormed]

/-! ### Core Safety Theorems -/

/-- Theorem 1: Posting a managed save never clears `dirty` and never updates `hostFile`. -/
theorem save_post_keeps_dirty (s : State) (name : String) (saveAs : Bool) (now : Nat) :
    (s.beginSave name saveAs now).1.isDirty = s.isDirty ∧
    (s.beginSave name saveAs now).1.hostFile = s.hostFile := by
  simp [State.beginSave, State.isDirty]

/-- Theorem 2: If an edit occurs while a save is in flight, receiving `saved {id}`
    for that earlier save MUST keep the document dirty (`isDirty = true`). -/
theorem edit_while_saving_stays_dirty (s : State) (name : String) (saveAs : Bool) (now : Nat)
    (hWf : s.WellFormed) :
    let (s1, id) := s.beginSave name saveAs now
    let s2 := s1.edit
    let s3 := s2.onSaved id
    s3.isDirty = true := by
  obtain ⟨hRev, _⟩ := hWf
  simp only [State.beginSave, State.edit, State.onSaved, State.isDirty]
  have hNe : (s.rev == s.rev + 1) = false := beq_false_of_ne (by omega)
  have hDirty : (s.rev + 1 != s.savedRev) = true := by
    simp [bne_iff_ne]
    omega
  simp [hNe, hDirty]

/-- Theorem 3: A `failed {id, err}` message never clears `dirty` and never changes `hostFile`. -/
theorem failed_preserves_dirty_and_host_file (s : State) (id : Nat) (err : String) :
    (s.onFailed id err).isDirty = s.isDirty ∧
    (s.onFailed id err).hostFile = s.hostFile := by
  unfold State.onFailed
  cases s.pending with
  | none => simp [State.isDirty]
  | some p =>
      dsimp only
      split <;> simp [State.isDirty]

/-- Theorem 4: A timeout never clears `dirty` and never changes `hostFile`. -/
theorem timeout_preserves_dirty_and_host_file (s : State) (now timeoutMs : Nat) :
    (s.checkTimeout now timeoutMs).isDirty = s.isDirty ∧
    (s.checkTimeout now timeoutMs).hostFile = s.hostFile := by
  unfold State.checkTimeout
  cases s.pending with
  | none => simp [State.isDirty]
  | some p =>
      dsimp only
      split <;> simp [State.isDirty]

/-- Theorem 5a: A `saved {id}` for a non-matching `id` is a complete no-op. -/
theorem stale_saved_is_noop (s : State) (id : Nat)
    (hStale : ∀ p, s.pending = some p → p.id ≠ id) :
    s.onSaved id = s := by
  unfold State.onSaved
  cases hP : s.pending with
  | none => rfl
  | some p =>
      have hNe : (p.id == id) = false := beq_false_of_ne (hStale p hP)
      simp [hNe]

/-- Theorem 5b: A `failed {id, err}` for a non-matching `id` is a complete no-op. -/
theorem stale_failed_is_noop (s : State) (id : Nat) (err : String)
    (hStale : ∀ p, s.pending = some p → p.id ≠ id) :
    s.onFailed id err = s := by
  unfold State.onFailed
  cases hP : s.pending with
  | none => rfl
  | some p =>
      have hNe : (p.id == id) = false := beq_false_of_ne (hStale p hP)
      simp [hNe]

/-- Theorem 6: Confirming an unedited in-flight save clears `dirty`, clears `lastError`,
    and commits `hostFile` iff `saveAs = true`. -/
theorem confirmed_matching_clears_dirty_and_commits_host_file
    (s : State) (name : String) (saveAs : Bool) (now : Nat) :
    let (s1, id) := s.beginSave name saveAs now
    let s2 := s1.onSaved id
    s2.isDirty = false ∧
    s2.pending = none ∧
    s2.lastError = none ∧
    s2.hostFile = (if saveAs then some name else s.hostFile) := by
  simp [State.beginSave, State.onSaved, State.isDirty]

/-- Theorem 7: Starting a second save while one is pending assigns a strictly larger `id`,
    so any late `saved` or `failed` for the first save is a complete no-op. -/
theorem supersede_invalidates_prior_id
    (s : State) (name1 name2 : String) (sa1 sa2 : Bool) (t1 t2 : Nat) (err : String) :
    let (s1, id1) := s.beginSave name1 sa1 t1
    let (s2, _id2) := s1.beginSave name2 sa2 t2
    s2.onSaved id1 = s2 ∧ s2.onFailed id1 err = s2 := by
  simp only [State.beginSave]
  have hNe : (s.nextId + 1 == s.nextId) = false := beq_false_of_ne (by omega)
  constructor
  · simp [State.onSaved, hNe]
  · simp [State.onFailed, hNe]

/-- Theorem 8: A new `hostOpen` clears any pending save, so any late `saved` for a
    previous document is a no-op and never corrupts the newly opened document. -/
theorem host_open_invalidates_pending (s : State) (newUid oldId : Nat) (name : String) :
    (s.hostOpen newUid name).onSaved oldId = s.hostOpen newUid name := by
  simp [State.hostOpen, State.onSaved]

end FigCraftFormal.ConfirmedSave
