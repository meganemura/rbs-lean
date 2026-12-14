import Rbs.BoundCall

/-! Project the operand supplied for one explicit upper-bound check.
A pending variable is represented by none. The predicate below requires
a concrete domain as evidence of a successful application. -/
namespace Rbs.BoundStages
open Reader BoundCall

def operand (substitute : Bool) (upper : Upper) (a p : Domain) : Option Domain :=
  match upper with
  | .fixed d => some d
  | .first => if substitute then some a else none
  | .second => if substitute then some p else none

def fits (bound : Option Domain) (b : Domain) : Bool :=
  match bound with
  | none => false
  | some d => Rbs.checkSpec b.field d.field

theorem applied_iff (upper : Upper) (a p b : Domain) :
    fits (operand true upper a p) b = true ↔ judge upper [a, p, b] = .accepted := by
  rw [accepted_three_iff]
  cases upper <;> simp [operand, fits, instantiate]

/-- For the shadowing initializer the source uses the second slot.
Capturing the first slot or failing to supply a domain can both be
witnessed by Integer, String, String. -/
theorem both_iff (renameRoot applyBound : Bool) :
    (∀ a p b, fits (operand applyBound (if renameRoot then .second else .first) a p) b = true ↔
      judge .second [a, p, b] = .accepted) ↔
      renameRoot = true ∧ applyBound = true := by
  constructor
  · intro h
    have inst := h ⟨false, .integer⟩ ⟨false, .string⟩ ⟨false, .string⟩
    cases renameRoot <;> cases applyBound <;> first | exact ⟨rfl, rfl⟩ | exact absurd inst (by decide +kernel)
  · rintro ⟨rfl, rfl⟩ a p b
    exact applied_iff .second a p b

/-- For a fixed bound the substitution switch has no effect. -/
theorem fixed (applyBound : Bool) (d a p b : Domain) :
    fits (operand applyBound (.fixed d) a p) b = true ↔
      judge (.fixed d) [a, p, b] = .accepted := by
  exact applied_iff (.fixed d) a p b

end Rbs.BoundStages
