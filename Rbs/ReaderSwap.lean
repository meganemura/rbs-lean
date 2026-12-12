import Rbs.GenericReader

/-!
Reorder two formal parameters, keeping the owner and both reader
variables fixed. The edit can either swap this child's arguments or
leave them untouched. Equal arguments can hide a missed update.
-/
namespace Rbs.ReaderSwap

open GenericReader (instantiate)

def read (owner x y variableName : String) (args : α × α) : Option α :=
  (instantiate ⟨owner, [x, y], variableName⟩ owner [args.1, args.2]).map Prod.snd

def Preserves (owner x y : String) (before after : α × α) : Prop :=
  read owner x y x before = read owner y x x after ∧
  read owner x y y before = read owner y x y after

private theorem reads (owner x y : String) (ne : x ≠ y) (args : α × α) :
    read owner x y x args = some args.1 ∧ read owner x y y args = some args.2 := by
  constructor
  · have first := (GenericReader.instantiate_iff ⟨owner, [x,y], x⟩ owner [args.1, args.2] 0 args.1).mpr
      (by simp [GenericReader.Spec, ne])
    unfold read
    rw [first]
    rfl
  · have second := (GenericReader.instantiate_iff ⟨owner, [x,y], y⟩ owner [args.1, args.2] 1 args.2).mpr
      (by simp [GenericReader.Spec, ne])
    unfold read
    rw [second]
    rfl

/-- Exact condition for preserving both readers on a concrete instance. -/
theorem preserves_iff (owner x y : String) (ne : x ≠ y) (before after : α × α) :
    Preserves owner x y before after ↔ after = before.swap := by
  obtain ⟨a, b⟩ := reads owner x y ne before
  obtain ⟨c, d⟩ := reads owner y x (Ne.symm ne) after
  unfold Preserves
  rw [a, b, c, d]
  simp [Prod.ext_iff, and_comm, eq_comm]

def applyEdit (swapped : Bool) (args : α × α) : α × α :=
  if swapped then args.swap else args

theorem concrete_iff (owner x y : String) (ne : x ≠ y) (swapped : Bool) (args : α × α) :
    Preserves owner x y args (applyEdit swapped args) ↔ swapped = true ∨ args.1 = args.2 := by
  rw [preserves_iff _ _ _ ne]
  cases swapped <;> simp [applyEdit, Prod.ext_iff, eq_comm]

/-- Distinct probes detect an unchanged argument order even if the
actual declarations used two identical arguments. -/
theorem universal_iff (owner x y : String) (ne : x ≠ y) (swapped : Bool) :
    (∀ (α : Type) (args : α × α), Preserves owner x y args (applyEdit swapped args)) ↔
      swapped = true := by
  constructor
  · intro all
    exact ((concrete_iff _ _ _ ne swapped (false, true)).mp (all Bool (false, true))).resolve_right
      (by decide)
  · intro h α args
    exact (concrete_iff _ _ _ ne swapped args).mpr (.inl h)

theorem family_iff (owner x y : String) (ne : x ≠ y) (swapped : ι → Bool)
    (args : ι → α × α) :
    (∀ i, Preserves owner x y (args i) (applyEdit (swapped i) (args i))) ↔
      ∀ i, swapped i = false → (args i).1 = (args i).2 := by
  simp only [concrete_iff _ _ _ ne]
  constructor
  · intro h i unchanged
    simpa [unchanged] using h i
  · intro h i
    cases e : swapped i with
    | false => exact .inr (h i e)
    | true => exact .inl rfl

/-- Orders compatible with two projected argument lists. This does not
assert which operation actually occurred. -/
def possible [DecidableEq α] (before after : α × α) : List Bool :=
  [false, true].filter fun move => decide (applyEdit move before = after)

theorem possible_iff [DecidableEq α] (before after : α × α) (move : Bool) :
    move ∈ possible before after ↔ applyEdit move before = after := by
  cases move <;> simp [possible]

theorem ambiguous_iff [DecidableEq α] (before after : α × α) :
    false ∈ possible before after ∧ true ∈ possible before after ↔
      before = after ∧ before.1 = before.2 := by
  simp only [possible_iff, applyEdit, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨rfl, swapped⟩
    exact ⟨rfl, (congrArg Prod.snd swapped)⟩
  · rintro ⟨rfl, eq⟩
    exact ⟨rfl, Prod.ext eq.symm eq⟩

theorem possible_preserves_iff [DecidableEq α] (owner x y : String) (ne : x ≠ y)
    (before after : α × α) :
    Preserves owner x y before after ↔ true ∈ possible before after := by
  rw [preserves_iff _ _ _ ne, possible_iff]
  exact eq_comm

end Rbs.ReaderSwap
