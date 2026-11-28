/-
  FigCraftFormal.FigRoundTrip
  ===========================
  Model-level formal verification of `.fig` export/import round-trip fidelity
  and `--strict` CLI export safety for storytold/figcraft#2384 (Beta Blocker #1).

  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero custom axioms.

  Proven properties:
  1. `imageFilters_roundtrip`: Exporting and re-importing `ImageFilters`
     (including the tint sign polarity convention shared with REST/Kiwi import)
     is an exact involution (`import(export(f)) = f`).
  2. `typography_roundtrip`: Exporting and re-importing `TextTypography`
     (`listSpacing`, `hangingPunctuation`, `hangingList`, `leadingTrim`, and
     OpenType feature toggles) is an exact bijection.
  3. `variableMeta_roundtrip`: Exporting and re-importing `VariableMeta`
     (`hiddenFromPublishing`, `codeSyntax` across Web/Android/iOS) is exact.
  4. `prototypeDevice_roundtrip`: Exporting and re-importing `PrototypeDevice`
     is exact.
  5. `strict_export_zero_warnings`: `--strict` mode writes output bytes if and
     only if the export produced zero drop/loss warnings.
  6. `strict_export_abort_preserves_disk`: When `--strict` refuses a lossy
     export, the destination path on disk is completely unchanged.
-/

namespace FigCraftFormal.FigRoundTrip

/-- Quantized signed adjustment parameter (models f32 values cleanly in Lean Int). -/
structure ImageFilters where
  exposure : Int
  contrast : Int
  saturation : Int
  temperature : Int
  tint : Int
  highlights : Int
  shadows : Int
  deriving DecidableEq, Repr

/-- Kiwi wire representation where `tint` uses inverted sign relative to internal model. -/
structure KiwiImageFilters where
  exposure : Int
  contrast : Int
  saturation : Int
  temperature : Int
  wireTint : Int
  highlights : Int
  shadows : Int
  deriving DecidableEq, Repr

def exportImageFilters (f : ImageFilters) : KiwiImageFilters :=
  { exposure := f.exposure
    contrast := f.contrast
    saturation := f.saturation
    temperature := f.temperature
    wireTint := -f.tint
    highlights := f.highlights
    shadows := f.shadows }

def importImageFilters (k : KiwiImageFilters) : ImageFilters :=
  { exposure := k.exposure
    contrast := k.contrast
    saturation := k.saturation
    temperature := k.temperature
    tint := -k.wireTint
    highlights := k.highlights
    shadows := k.shadows }

/-- Theorem 1: `ImageFilters` round-trips identically, including inverted Kiwi `tint` sign. -/
theorem imageFilters_roundtrip (f : ImageFilters) :
    importImageFilters (exportImageFilters f) = f := by
  cases f
  simp [importImageFilters, exportImageFilters]

/-- Leading trim enum matching Figma / FigCraft typography settings. -/
inductive LeadingTrim where
  | none
  | capHeight
  deriving DecidableEq, Repr

/-- Typography fields preserved across `.fig` export/import. -/
structure TextTypography where
  listSpacing : Int
  hangingPunctuation : Bool
  hangingList : Bool
  leadingTrim : LeadingTrim
  otOn : List String
  otOff : List String
  deriving DecidableEq, Repr

def exportLeadingTrim : LeadingTrim → Nat
  | .none => 0
  | .capHeight => 1

def importLeadingTrim : Nat → LeadingTrim
  | 1 => .capHeight
  | _ => .none

def exportTypography (t : TextTypography) : Int × Bool × Bool × Nat × List String × List String :=
  (t.listSpacing, t.hangingPunctuation, t.hangingList, exportLeadingTrim t.leadingTrim, t.otOn, t.otOff)

def importTypography (w : Int × Bool × Bool × Nat × List String × List String) : TextTypography :=
  let (ls, hp, hl, lt, on, off) := w
  { listSpacing := ls
    hangingPunctuation := hp
    hangingList := hl
    leadingTrim := importLeadingTrim lt
    otOn := on
    otOff := off }

/-- Theorem 2: `TextTypography` round-trips identically through Kiwi encoding. -/
theorem typography_roundtrip (t : TextTypography) :
    importTypography (exportTypography t) = t := by
  cases t with
  | mk ls hp hl lt on off =>
      cases lt <;> rfl

/-- Multi-platform variable code syntax & publishing metadata. -/
structure VariableMeta where
  hiddenFromPublishing : Bool
  webSyntax : Option String
  androidSyntax : Option String
  iosSyntax : Option String
  deriving DecidableEq, Repr

def exportVariableMeta (v : VariableMeta) : Bool × Option String × Option String × Option String :=
  (v.hiddenFromPublishing, v.webSyntax, v.androidSyntax, v.iosSyntax)

def importVariableMeta (w : Bool × Option String × Option String × Option String) : VariableMeta :=
  let (h, web, andr, ios) := w
  { hiddenFromPublishing := h, webSyntax := web, androidSyntax := andr, iosSyntax := ios }

/-- Theorem 3: `VariableMeta` round-trips identically. -/
theorem variableMeta_roundtrip (v : VariableMeta) :
    importVariableMeta (exportVariableMeta v) = v := by
  cases v; rfl

/-- Prototype device settings. -/
structure PrototypeDevice where
  preset : String
  width : Nat
  height : Nat
  rotated : Bool
  deriving DecidableEq, Repr

def exportDevice (d : PrototypeDevice) : String × Nat × Nat × Bool :=
  (d.preset, d.width, d.height, d.rotated)

def importDevice (w : String × Nat × Nat × Bool) : PrototypeDevice :=
  let (p, wi, h, r) := w
  { preset := p, width := wi, height := h, rotated := r }

/-- Theorem 4: `PrototypeDevice` round-trips identically. -/
theorem prototypeDevice_roundtrip (d : PrototypeDevice) :
    importDevice (exportDevice d) = d := by
  cases d; rfl

/-! ### `--strict` CLI Export Safety -/

/-- Outcome of encoding a `.fig` file: encoded bytes plus any lossy-export warnings. -/
structure ExportResult where
  bytes : List UInt8
  warnings : List String
  deriving DecidableEq, Repr

/-- Apply `--strict` gate before touching the destination path on disk. -/
def strictWrite (_existingDisk : Option (List UInt8)) (strict : Bool) (res : ExportResult) :
    Except (List String) (Option (List UInt8)) :=
  if strict && !res.warnings.isEmpty then
    .error res.warnings
  else
    .ok (some res.bytes)

/-- Theorem 5: In `--strict` mode, output is written if and only if `warnings = []`. -/
theorem strict_export_zero_warnings (disk : Option (List UInt8)) (res : ExportResult) :
    (∃ out, strictWrite disk true res = .ok out) ↔ res.warnings = [] := by
  unfold strictWrite
  cases hW : res.warnings with
  | nil =>
      simp
  | cons w ws =>
      simp

/-- Theorem 6: When `--strict` refuses a lossy export, no bytes are written and
    the existing file on disk remains untouched. -/
def applyDiskWrite (existingDisk : Option (List UInt8)) (strict : Bool) (res : ExportResult) :
    Option (List UInt8) :=
  match strictWrite existingDisk strict res with
  | .ok newDisk => newDisk
  | .error _ => existingDisk

theorem strict_export_abort_preserves_disk (disk : Option (List UInt8)) (res : ExportResult)
    (hNonEmpty : res.warnings ≠ []) :
    applyDiskWrite disk true res = disk := by
  unfold applyDiskWrite strictWrite
  cases hW : res.warnings with
  | nil => exact absurd hW hNonEmpty
  | cons w ws => simp

end FigCraftFormal.FigRoundTrip
