/-!
# FigCraftFormal.Cost

An instrumented cost monad (`Timed α`) for machine-checked worst-case step-bound proofs.

Every algorithm modeled in `FigCraftFormal` runs inside `Timed` and explicitly pays
concrete step ticks for every node visit, lookup, payload diff, `Arc` refcount bump,
and record decode. Theorems proved over `Timed.steps` yield exact closed-form upper
bounds for all input sizes `N ∈ ℕ` and budgets `B ∈ ℕ`, which are mirrored verbatim by
`CheckedMeter` assertions in Rust (`crates/doc` and `crates/collab`).
-/

namespace FigCraftFormal

/-- A computation result paired with its exact abstract step count. -/
structure Timed (α : Type) where
  val : α
  steps : Nat
  deriving Repr, DecidableEq

namespace Timed

@[inline] def pure {α : Type} (x : α) : Timed α :=
  ⟨x, 0⟩

@[inline] def tick {α : Type} (k : Nat) (x : α) : Timed α :=
  ⟨x, k⟩

@[inline] def bind {α β : Type} (m : Timed α) (f : α → Timed β) : Timed β :=
  let r := f m.val
  ⟨r.val, m.steps + r.steps⟩

@[inline] def map {α β : Type} (f : α → β) (m : Timed α) : Timed β :=
  ⟨f m.val, m.steps⟩

instance : Monad Timed where
  pure := Timed.pure
  bind := Timed.bind
  map := Timed.map

@[simp] theorem pure_val {α : Type} (x : α) : (Timed.pure x).val = x := rfl
@[simp] theorem pure_steps {α : Type} (x : α) : (Timed.pure x).steps = 0 := rfl
@[simp] theorem tick_val {α : Type} (k : Nat) (x : α) : (Timed.tick k x).val = x := rfl
@[simp] theorem tick_steps {α : Type} (k : Nat) (x : α) : (Timed.tick k x).steps = k := rfl
@[simp] theorem bind_val {α β : Type} (m : Timed α) (f : α → Timed β) :
    (m.bind f).val = (f m.val).val := rfl
@[simp] theorem bind_steps {α β : Type} (m : Timed α) (f : α → Timed β) :
    (m.bind f).steps = m.steps + (f m.val).steps := rfl
@[simp] theorem map_val {α β : Type} (f : α → β) (m : Timed α) :
    (m.map f).val = f m.val := rfl
@[simp] theorem map_steps {α β : Type} (f : α → β) (m : Timed α) :
    (m.map f).steps = m.steps := rfl

/-- Step-tracked left fold over a list. -/
def foldlM {α β : Type} (f : α → β → Timed α) (init : α) : List β → Timed α
  | [] => Timed.pure init
  | x :: xs =>
    let r1 := f init x
    let r2 := foldlM f r1.val xs
    ⟨r2.val, r1.steps + r2.steps⟩

@[simp] theorem foldlM_nil {α β : Type} (f : α → β → Timed α) (init : α) :
    foldlM f init [] = Timed.pure init := rfl

@[simp] theorem foldlM_cons_val {α β : Type} (f : α → β → Timed α) (init : α) (x : β) (xs : List β) :
    (foldlM f init (x :: xs)).val = (foldlM f (f init x).val xs).val := rfl

@[simp] theorem foldlM_cons_steps {α β : Type} (f : α → β → Timed α) (init : α) (x : β) (xs : List β) :
    (foldlM f init (x :: xs)).steps = (f init x).steps + (foldlM f (f init x).val xs).steps := rfl

/-- If every step of `foldlM` costs at most `k`, the whole fold costs at most `k * xs.length`. -/
theorem foldlM_steps_le_const {α β : Type} (f : α → β → Timed α) (k : Nat)
    (h : ∀ a b, (f a b).steps ≤ k) :
    ∀ (init : α) (xs : List β), (foldlM f init xs).steps ≤ k * xs.length := by
  intro init xs
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [foldlM_cons_steps, List.length_cons, Nat.mul_succ]
    have h1 := h init x
    have h2 := ih (f init x).val
    omega

/-- Step-tracked map over a list. -/
def mapM {α β : Type} (f : α → Timed β) : List α → Timed (List β)
  | [] => Timed.pure []
  | x :: xs =>
    let r1 := f x
    let r2 := mapM f xs
    ⟨r1.val :: r2.val, r1.steps + r2.steps⟩

@[simp] theorem mapM_nil {α β : Type} (f : α → Timed β) :
    mapM f [] = Timed.pure [] := rfl

@[simp] theorem mapM_cons_val {α β : Type} (f : α → Timed β) (x : α) (xs : List α) :
    (mapM f (x :: xs)).val = (f x).val :: (mapM f xs).val := rfl

@[simp] theorem mapM_cons_steps {α β : Type} (f : α → Timed β) (x : α) (xs : List α) :
    (mapM f (x :: xs)).steps = (f x).steps + (mapM f xs).steps := rfl

theorem mapM_steps_le_const {α β : Type} (f : α → Timed β) (k : Nat)
    (h : ∀ x, (f x).steps ≤ k) :
    ∀ (xs : List α), (mapM f xs).steps ≤ k * xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [mapM_cons_steps, List.length_cons, Nat.mul_succ]
    have h1 := h x
    omega

end Timed
end FigCraftFormal
