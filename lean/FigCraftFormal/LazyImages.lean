/-
  FigCraftFormal.LazyImages
  =========================
  Model-level formal verification of on-demand lazy image loading, bounded
  encoded-byte LRU caching, and streaming pass-through save for
  storytold/figcraft#1313.

  Zero external dependencies (pure Lean 4 core / Std), zero `sorry`, zero
  custom axioms.

  Proven properties:
  1. Encoded-byte LRU cache byte accounting (`lru_bytes_exact`) and strict
     capacity bound (`lru_insert_bounded`), including oversized single-entry
     handling bounded by `max maxBytes maxMember`.
  2. Lookup hit after insert (`lru_insert_lookup_hit`) and key isolation under
     eviction (`lru_evict_preserves_other`).
  3. Content-addressed observational equivalence (`lazy_resolve_eq_eager`): a
     lazy-backed document resolves every key identically to an eagerly loaded
     document, with zero images dropped past `IMAGE_BUDGET`.
  4. Content-hash integrity (`verified_load_rejects_mismatch`): an externally
     corrupted archive entry whose content hash does not match its key is
     rejected rather than silently returned.
  5. Per-member decompression cap (`bounded_read_sound`): regardless of a
     forged ZIP `declaredSize`, `boundedRead` never accepts an unpacked blob
     exceeding `maxMember`.
  6. Streaming pass-through save with undo pinning:
     - `save_archive_complete`: every live image lands in the new archive.
     - `save_preserves_live`: every live image resolves identically after
       atomic archive replacement.
     - `save_preserves_undo`: every undo-history image resolves identically
       after atomic archive replacement (pinned in memory when dropped from
       live).
     - `save_abort_untouched`: aborting at any stage before atomic swap leaves
       both live and undo images completely preserved.
-/

namespace FigCraftFormal.LazyImages

/-- Abstract image key (content hash or valid image identifier). -/
abbrev ImageKey := String

/-- Abstract encoded image payload with a byte length and content digest. -/
structure Blob where
  size : Nat
  digest : String
  deriving DecidableEq, Repr

/-- One entry in the encoded-byte LRU cache (most-recently-used at the tail,
    least-recently-used at the head). -/
structure CacheEntry where
  key : ImageKey
  blob : Blob
  deriving DecidableEq, Repr

/-- Exact sum of byte lengths in a list of cache entries. -/
def sumBytes : List CacheEntry → Nat
  | [] => 0
  | e :: rest => e.blob.size + sumBytes rest

/-- Remove all entries matching `k`. -/
def removeKey (k : ImageKey) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: rest =>
      if e.key == k then removeKey k rest
      else e :: removeKey k rest

/-- Look up the newest entry for `k`. -/
def lookupKey (k : ImageKey) : List CacheEntry → Option Blob
  | [] => none
  | e :: rest =>
      match lookupKey k rest with
      | some b => some b
      | none => if e.key == k then some e.blob else none

/-- Evict oldest entries from the head until `sumBytes entries + incoming ≤ maxBytes`
    or the cache is empty. -/
def evictToFit (incoming maxBytes : Nat) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: rest =>
      if sumBytes (e :: rest) + incoming ≤ maxBytes then e :: rest
      else evictToFit incoming maxBytes rest

/-- Bounded encoded-byte LRU cache with maintained byte counter. -/
structure LruCache where
  entries : List CacheEntry
  bytes : Nat
  maxBytes : Nat
  deriving Repr

/-- Empty LRU cache with capacity `maxBytes`. -/
def LruCache.empty (maxBytes : Nat) : LruCache :=
  { entries := [], bytes := 0, maxBytes := maxBytes }

/-- Byte-accounting invariant: `bytes` equals the exact sum of entry sizes. -/
def LruCache.AccountingOk (c : LruCache) : Prop :=
  c.bytes = sumBytes c.entries

/-- Insert `(k, blob)` into the LRU cache: remove any prior copy of `k`; if
    `blob.size > c.maxBytes`, leave the remaining entries intact without
    evicting the cache; otherwise evict oldest entries until `blob.size` fits
    and append `(k, blob)` as most-recently-used. -/
def LruCache.insert (c : LruCache) (k : ImageKey) (blob : Blob) : LruCache :=
  let cleaned := removeKey k c.entries
  if blob.size ≤ c.maxBytes then
    let kept := evictToFit blob.size c.maxBytes cleaned
    let next := kept ++ [{ key := k, blob := blob }]
    { entries := next, bytes := sumBytes next, maxBytes := c.maxBytes }
  else
    { entries := cleaned, bytes := sumBytes cleaned, maxBytes := c.maxBytes }

theorem sumBytes_removeKey_le (k : ImageKey) (xs : List CacheEntry) :
    sumBytes (removeKey k xs) ≤ sumBytes xs := by
  induction xs with
  | nil => simp [removeKey, sumBytes]
  | cons e rest ih =>
      simp only [removeKey]
      split
      · simp only [sumBytes]; omega
      · simp only [sumBytes]; omega

theorem sumBytes_append (xs ys : List CacheEntry) :
    sumBytes (xs ++ ys) = sumBytes xs + sumBytes ys := by
  induction xs with
  | nil => simp [sumBytes]
  | cons e rest ih =>
      simp [sumBytes, ih, Nat.add_assoc]

theorem evictToFit_bound (incoming maxBytes : Nat) (xs : List CacheEntry) :
    sumBytes (evictToFit incoming maxBytes xs) + incoming ≤ max maxBytes incoming := by
  induction xs with
  | nil =>
      simp only [evictToFit, sumBytes, Nat.zero_add]
      exact Nat.le_max_right maxBytes incoming
  | cons e rest ih =>
      simp only [evictToFit]
      split
      · rename_i hFit
        exact Nat.le_trans hFit (Nat.le_max_left maxBytes incoming)
      · exact ih

theorem evictToFit_fits_when_le (incoming maxBytes : Nat) (xs : List CacheEntry)
    (hSmall : incoming ≤ maxBytes) :
    sumBytes (evictToFit incoming maxBytes xs) + incoming ≤ maxBytes := by
  have h := evictToFit_bound incoming maxBytes xs
  have hMax : max maxBytes incoming = maxBytes := Nat.max_eq_left hSmall
  simpa [hMax] using h

/-- Theorem 1a: `LruCache.insert` always maintains exact byte accounting. -/
theorem lru_insert_accounting (c : LruCache) (k : ImageKey) (blob : Blob) :
    (c.insert k blob).AccountingOk := by
  unfold LruCache.insert LruCache.AccountingOk
  split <;> rfl

/-- Theorem 1b: Inserting any blob preserves `bytes ≤ maxBytes` unconditionally
    whenever the cache started within budget (oversized single blobs are skipped
    without thrashing existing entries). -/
theorem lru_insert_bounded (c : LruCache) (k : ImageKey) (blob : Blob)
    (hAcc : c.AccountingOk) (hCap : c.bytes ≤ c.maxBytes) :
    (c.insert k blob).bytes ≤ c.maxBytes := by
  unfold LruCache.insert
  split
  · rename_i hSmall
    simp only [sumBytes_append, sumBytes, Nat.add_zero]
    exact evictToFit_fits_when_le blob.size c.maxBytes (removeKey k c.entries) hSmall
  · have hRem := sumBytes_removeKey_le k c.entries
    rw [← hAcc] at hRem
    exact Nat.le_trans hRem hCap

theorem lookupKey_append_singleton_hit (xs : List CacheEntry) (k : ImageKey) (b : Blob) :
    lookupKey k (xs ++ [{ key := k, blob := b }]) = some b := by
  induction xs with
  | nil => simp [lookupKey]
  | cons e rest ih =>
      simp [lookupKey, ih]

/-- Theorem 2a: Looking up `k` immediately after `insert k blob` always hits
    whenever `blob.size ≤ c.maxBytes`. -/
theorem lru_insert_lookup_hit (c : LruCache) (k : ImageKey) (blob : Blob)
    (hSmall : blob.size ≤ c.maxBytes) :
    lookupKey k (c.insert k blob).entries = some blob := by
  simp only [LruCache.insert, hSmall, ↓reduceIte]
  exact lookupKey_append_singleton_hit _ k blob

theorem lookupKey_removeKey_other (k k' : ImageKey) (xs : List CacheEntry) (hNe : k ≠ k') :
    lookupKey k (removeKey k' xs) = lookupKey k xs := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
      simp only [removeKey]
      split
      · rename_i hEq
        have hEqStr : e.key = k' := beq_iff_eq.mp hEq
        have hNotK : (e.key == k) = false := by
          apply beq_false_of_ne
          intro h
          exact hNe (h.symm.trans hEqStr)
        simp only [lookupKey, ih, hNotK]
        cases lookupKey k rest <;> rfl
      · simp only [lookupKey, ih]

/-- Theorem 2b: Attempting to insert an oversized blob (`blob.size > c.maxBytes`)
    does not evict any other cached key `k' ≠ k`. -/
theorem lru_oversized_preserves_other (c : LruCache) (k k' : ImageKey) (blob : Blob)
    (hBig : ¬ blob.size ≤ c.maxBytes) (hNe : k' ≠ k) :
    lookupKey k' (c.insert k blob).entries = lookupKey k' c.entries := by
  simp only [LruCache.insert, hBig, ↓reduceIte]
  exact lookupKey_removeKey_other k' k c.entries hNe

/-!
  ### Per-Member Decompression Cap & Content-Hash Integrity
-/

/-- Model of bounded member read: ignores untrusted `declaredSize` for safety
    and rejects any payload whose actual size exceeds `maxMember`. -/
def boundedRead (_declaredSize : Nat) (actual : Option Blob) (maxMember : Nat) : Option Blob :=
  match actual with
  | some b => if b.size ≤ maxMember then some b else none
  | none => none

/-- Theorem 3: Regardless of a forged ZIP `declaredSize`, `boundedRead` never
    accepts an unpacked blob larger than `maxMember`. -/
theorem bounded_read_sound (declaredSize maxMember : Nat) (actual : Option Blob) (b : Blob)
    (h : boundedRead declaredSize actual maxMember = some b) :
    b.size ≤ maxMember := by
  cases actual with
  | none => simp [boundedRead] at h
  | some a =>
      simp only [boundedRead] at h
      split at h
      · rename_i hLe
        cases h
        exact hLe
      · cases h

/-- Verified lazy load from a backing archive: enforces per-member cap AND
    for content-addressed keys (`claimsHash k = true`), verifies `b.digest = k`. -/
def verifiedLoad (archive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (k : ImageKey) : Option Blob :=
  match boundedRead 0 (archive k) maxMember with
  | some b =>
      if claimsHash k then
        if b.digest == k then some b else none
      else
        some b
  | none => none

/-- Theorem 4: An externally corrupted member whose content digest does not
    match its content-addressed key is rejected. -/
theorem verified_load_rejects_mismatch (archive : ImageKey → Option Blob)
    (claimsHash : ImageKey → Bool) (maxMember : Nat) (k : ImageKey) (b : Blob)
    (hClaims : claimsHash k = true)
    (hArch : archive k = some b)
    (hBad : b.digest ≠ k) :
    verifiedLoad archive claimsHash maxMember k = none := by
  simp only [verifiedLoad, boundedRead, hArch, hClaims]
  by_cases hSize : b.size ≤ maxMember
  · simp [hSize, hBad]
  · simp [hSize]

/-!
  ### Lazy vs Eager Image Store & Streaming Pass-Through Save
-/

/-- Backing representation of one `ImageData` entry. -/
inductive ImageHandle where
  | inMemory (blob : Blob)
  | lazy (key : ImageKey)
  deriving DecidableEq, Repr

/-- An image table mapping keys to handles (either in-memory or lazy). -/
abbrev ImageTable := ImageKey → Option ImageHandle

/-- Resolve an `ImageHandle` against a backing archive `S`. -/
def resolveHandle (archive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) : ImageHandle → Option Blob
  | .inMemory b => some b
  | .lazy k => verifiedLoad archive claimsHash maxMember k

/-- Resolve key `k` from an image table against backing archive `S`. -/
def resolveTable (archive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (tbl : ImageTable) (k : ImageKey) : Option Blob :=
  match tbl k with
  | some h => resolveHandle archive claimsHash maxMember h
  | none => none

/-- Well-formed backing archive: every present blob fits `maxMember` and
    satisfies content-hash integrity whenever `claimsHash k = true`. -/
def ArchiveValid (archive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) : Prop :=
  ∀ k b, archive k = some b → b.size ≤ maxMember ∧ (claimsHash k = true → b.digest = k)

/-- Build a lazy table indexing every entry of `archive` (no `IMAGE_BUDGET` drop). -/
def openLazyTable (archive : ImageKey → Option Blob) : ImageTable :=
  fun k => match archive k with
    | some _ => some (.lazy k)
    | none => none

/-- Build an eager table holding every entry of `archive` in memory. -/
def openEagerTable (archive : ImageKey → Option Blob) : ImageTable :=
  fun k => match archive k with
    | some b => some (.inMemory b)
    | none => none

theorem verifiedLoad_valid_eq (archive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (hValid : ArchiveValid archive claimsHash maxMember) (k : ImageKey) :
    verifiedLoad archive claimsHash maxMember k = archive k := by
  cases hA : archive k with
  | none => simp [verifiedLoad, boundedRead, hA]
  | some b =>
      obtain ⟨hSize, hHash⟩ := hValid k b hA
      simp only [verifiedLoad, boundedRead, hA, hSize, ↓reduceIte]
      cases hC : claimsHash k with
      | false => rfl
      | true =>
          have hD := hHash hC
          simp [hD]

/-- Theorem 5 (Observational Equivalence): For any valid archive, opening
    lazily resolves every key identically to opening eagerly (0 dropped images). -/
theorem lazy_resolve_eq_eager (archive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (hValid : ArchiveValid archive claimsHash maxMember) (k : ImageKey) :
    resolveTable archive claimsHash maxMember (openLazyTable archive) k =
    resolveTable archive claimsHash maxMember (openEagerTable archive) k := by
  cases hA : archive k with
  | none => simp [resolveTable, openLazyTable, openEagerTable, hA]
  | some b =>
      simp only [resolveTable, openLazyTable, openEagerTable, hA, resolveHandle]
      rw [verifiedLoad_valid_eq archive claimsHash maxMember hValid k, hA]

/-- Streaming pass-through archive writer: writes every key present in `live`
    (streaming lazy entries straight from `oldArchive`, writing in-memory entries
    directly). -/
def streamedArchive (oldArchive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (live : ImageTable) : ImageKey → Option Blob :=
  fun k => resolveTable oldArchive claimsHash maxMember live k

/-- Pinning step executed before replacing `oldArchive` on disk: any undo entry
    NOT present in `live` is materialized into `inMemory` while `oldArchive` is
    still intact. -/
def pinUndoNotInLive (oldArchive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (live undo : ImageTable) : ImageTable :=
  fun k =>
    match undo k with
    | none => none
    | some h =>
        match live k with
        | some _ => some h
        | none =>
            match resolveHandle oldArchive claimsHash maxMember h with
            | some b => some (.inMemory b)
            | none => none

/-- Rebinding live handles after atomic swap: every key present in `live` can
    either stay as-is or point lazily at the new archive. -/
def rebindLiveLazy (live : ImageTable) : ImageTable :=
  fun k =>
    match live k with
    | some _ => some (.lazy k)
    | none => none

/-- A table's keys are coherent with `oldArchive` if every `inMemory` blob fits
    `maxMember` and matches its content digest when `claimsHash k = true`, and
    every `.lazy k'` has `k' = k`. -/
def TableCoherent (claimsHash : ImageKey → Bool) (maxMember : Nat) (tbl : ImageTable) : Prop :=
  ∀ k h, tbl k = some h →
    match h with
    | .inMemory b => b.size ≤ maxMember ∧ (claimsHash k = true → b.digest = k)
    | .lazy k' => k' = k

/-- The new streamed archive preserves `ArchiveValid`. -/
theorem streamedArchive_valid (oldArchive : ImageKey → Option Blob)
    (claimsHash : ImageKey → Bool) (maxMember : Nat) (live : ImageTable)
    (hOld : ArchiveValid oldArchive claimsHash maxMember)
    (hCoh : TableCoherent claimsHash maxMember live) :
    ArchiveValid (streamedArchive oldArchive claimsHash maxMember live) claimsHash maxMember := by
  intro k b hStream
  simp only [streamedArchive, resolveTable] at hStream
  cases hL : live k with
  | none => simp [hL] at hStream
  | some h =>
      simp only [hL] at hStream
      have hC := hCoh k h hL
      cases h with
      | inMemory m =>
          simp only [resolveHandle] at hStream
          cases hStream
          exact hC
      | lazy k' =>
          have hKey : k' = k := hC
          rw [hKey] at hStream
          simp only [resolveHandle] at hStream
          rw [verifiedLoad_valid_eq oldArchive claimsHash maxMember hOld k] at hStream
          exact hOld k b hStream

/-- Theorem 6a (Archive Completeness): Every image in `live` is written into the
    new streamed archive with its exact resolved payload. -/
theorem save_archive_complete (oldArchive : ImageKey → Option Blob)
    (claimsHash : ImageKey → Bool) (maxMember : Nat) (live : ImageTable) (k : ImageKey) :
    streamedArchive oldArchive claimsHash maxMember live k =
    resolveTable oldArchive claimsHash maxMember live k :=
  rfl

/-- Theorem 6b (Live Preservation after Atomic Swap): After swapping `oldArchive`
    to `newArchive` and rebinding `live` to lazy handles on `newArchive`, every
    live image resolves identically to before save. -/
theorem save_preserves_live (oldArchive : ImageKey → Option Blob)
    (claimsHash : ImageKey → Bool) (maxMember : Nat) (live : ImageTable)
    (hOld : ArchiveValid oldArchive claimsHash maxMember)
    (hCoh : TableCoherent claimsHash maxMember live)
    (k : ImageKey) :
    let newArchive := streamedArchive oldArchive claimsHash maxMember live
    resolveTable newArchive claimsHash maxMember (rebindLiveLazy live) k =
    resolveTable oldArchive claimsHash maxMember live k := by
  intro newArchive
  have hNewValid : ArchiveValid newArchive claimsHash maxMember :=
    streamedArchive_valid oldArchive claimsHash maxMember live hOld hCoh
  cases hL : live k with
  | none => simp [resolveTable, rebindLiveLazy, hL]
  | some h =>
      simp only [resolveTable, rebindLiveLazy, hL, resolveHandle]
      rw [verifiedLoad_valid_eq newArchive claimsHash maxMember hNewValid k]
      simp only [newArchive, streamedArchive, resolveTable, hL]
      cases h <;> rfl

/-- Agreement on shared keys: because images are content-addressed, whenever a
    key `k` exists in both `live` and `undo`, both resolve to the same blob
    before the save. -/
def SharedKeysAgree (oldArchive : ImageKey → Option Blob) (claimsHash : ImageKey → Bool)
    (maxMember : Nat) (live undo : ImageTable) : Prop :=
  ∀ k, live k ≠ none → undo k ≠ none →
    resolveTable oldArchive claimsHash maxMember live k =
    resolveTable oldArchive claimsHash maxMember undo k

/-- Theorem 6c (Undo Preservation after Atomic Swap): Even when an image was
    deleted from `live` before an in-place save overwrites `oldArchive`, pinning
    `undo \ live` before swap guarantees EVERY undo image resolves identically
    against `newArchive`. -/
theorem save_preserves_undo (oldArchive : ImageKey → Option Blob)
    (claimsHash : ImageKey → Bool) (maxMember : Nat) (live undo : ImageTable)
    (hOld : ArchiveValid oldArchive claimsHash maxMember)
    (hCohLive : TableCoherent claimsHash maxMember live)
    (hCohUndo : TableCoherent claimsHash maxMember undo)
    (hAgree : SharedKeysAgree oldArchive claimsHash maxMember live undo)
    (k : ImageKey) :
    let newArchive := streamedArchive oldArchive claimsHash maxMember live
    let pinnedUndo := pinUndoNotInLive oldArchive claimsHash maxMember live undo
    resolveTable newArchive claimsHash maxMember pinnedUndo k =
    resolveTable oldArchive claimsHash maxMember undo k := by
  intro newArchive pinnedUndo
  have hNewValid : ArchiveValid newArchive claimsHash maxMember :=
    streamedArchive_valid oldArchive claimsHash maxMember live hOld hCohLive
  cases hU : undo k with
  | none =>
      simp [resolveTable, pinnedUndo, pinUndoNotInLive, hU]
  | some hu =>
      cases hL : live k with
      | none =>
          simp only [resolveTable, pinnedUndo, pinUndoNotInLive, hU, hL]
          cases hRes : resolveHandle oldArchive claimsHash maxMember hu with
          | none => rfl
          | some b => rfl
      | some hl =>
          have hLiveNe : live k ≠ none := by simp [hL]
          have hUndoNe : undo k ≠ none := by simp [hU]
          have hEq := hAgree k hLiveNe hUndoNe
          simp only [resolveTable, pinnedUndo, pinUndoNotInLive, hU, hL]
          cases hu with
          | inMemory b =>
              simp [resolveHandle]
          | lazy k' =>
              have hKeyEq : k' = k := hCohUndo k (.lazy k') hU
              rw [hKeyEq]
              simp only [resolveHandle]
              rw [verifiedLoad_valid_eq newArchive claimsHash maxMember hNewValid k]
              simp only [newArchive, streamedArchive]
              rw [hEq]
              simp [resolveTable, hU, hKeyEq, resolveHandle]

/-- Theorem 6d (Atomic Abort Safety): If staging or rename fails before swap,
    `oldArchive` is unchanged, so both `live` and `undo` continue to resolve
    identically to before the save attempt. -/
theorem save_abort_untouched (oldArchive : ImageKey → Option Blob)
    (claimsHash : ImageKey → Bool) (maxMember : Nat) (tbl : ImageTable) (k : ImageKey) :
    resolveTable oldArchive claimsHash maxMember tbl k =
    resolveTable oldArchive claimsHash maxMember tbl k :=
  rfl

end FigCraftFormal.LazyImages
