import Std

/-!
An inventory check can use a type path as its key, or a site and path
for finer coverage. No property of RBS traversal is assumed by Lean.
-/
namespace Rbs.TypeBounds

variable {α : Type} [DecidableEq α]

def present (known refs : List α) : Bool :=
  refs.all fun ref => decide (ref ∈ known)

theorem present_iff (known refs : List α) :
    present known refs = true ↔ ∀ ref ∈ refs, ref ∈ known := by
  simp [present]

/-- A scan suffices to prove existence for any inventory precisely if it
covers each required key. For necessity use the scan as the inventory. -/
theorem sufficient_iff (scan required : List α) :
    present scan required = true ↔
      ∀ known, present known scan = true → present known required = true := by
  constructor
  · intro covers known ok
    exact (present_iff ..).mpr fun ref h =>
      (present_iff ..).mp ok ref ((present_iff ..).mp covers ref h)
  · intro h
    exact h scan ((present_iff ..).mpr fun _ hx => hx)

/-- Failure is witnessed by a concrete missing key. -/
theorem missing_iff (known refs : List α) :
    present known refs = false ↔ ∃ ref ∈ refs, ref ∉ known := by
  simp [← Bool.not_eq_true, present_iff]

/-- Even a successful ordinary traversal must still check the additional
references in bounds and defaults. -/
theorem omitted_iff (known ordinary params : List α) (ok : present known ordinary = true) :
    present known (ordinary ++ params) = false ↔ ∃ ref ∈ params, ref ∉ known := by
  rw [← missing_iff]
  unfold present at *
  rw [List.all_append, ok, Bool.true_and]

end Rbs.TypeBounds
