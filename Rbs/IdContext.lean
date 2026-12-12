import Rbs.MapSpecialization

/-! Projection of the observed [A] (A) -> A call when the
written type argument is an Array instance. -/
namespace Rbs.IdContext

open MapSpecialization (TypeExpr)

structure Contract where
  argument : TypeExpr
  result : TypeExpr
  deriving DecidableEq

def project : Option TypeExpr → Option Contract
  | some (.generic "::Array" element) =>
    let array := TypeExpr.generic "::Array" element
    some ⟨array, array⟩
  | _ => none

theorem project_iff (argument : Option TypeExpr) (selected : Contract) :
    project argument = some selected ↔
      ∃ element, argument = some (.generic "::Array" element) ∧
        selected.argument = .generic "::Array" element ∧ selected.result = .generic "::Array" element := by
  constructor
  · intro same
    cases argument with
    | none => simp [project] at same
    | some typ =>
      cases typ with
      | named name => simp [project] at same
      | generic name element =>
        by_cases array : name = "::Array"
        · subst name
          cases (show ⟨.generic "::Array" element, .generic "::Array" element⟩ = selected by
            simpa [project] using same)
          exact ⟨element, rfl, rfl, rfl⟩
        · simp [project, array] at same
  · rintro ⟨element, rfl, argument, result⟩
    cases selected
    simp_all [project]

theorem same_type (argument : Option TypeExpr) (selected : Contract)
    (applied : project argument = some selected) :
    selected.argument = selected.result := by
  obtain ⟨_, _, input, output⟩ := (project_iff argument selected).mp applied
  exact input.trans output.symm

end Rbs.IdContext
