import Rbs.Multi

open Rbs.Multi

private def optionalToRequired : Field := ⟨"id", ⟨false, false, .integer⟩, ⟨true, false, .integer⟩⟩
private def bothRequired : Field := ⟨"id", ⟨true, false, .integer⟩, ⟨true, false, .integer⟩⟩
private def conflict := [optionalToRequired, bothRequired]

-- The first field alone suggests an absent key as a witness, but the second
-- requires the key on both sides. Every row satisfying both sources passes.
example : checkSpec conflict = false := by rfl
example : Spec conflict := by
  intro row accepted
  have required := accepted bothRequired (by simp [conflict])
  intro f mem
  simp [conflict] at mem
  rcases mem with rfl | rfl <;> exact required

-- Guard the raw aligned list before treating its diagnostics as evidence.
example : verdict conflict = none := by rfl
example : verdict [bothRequired, optionalToRequired] = none := by rfl
example : verdict [bothRequired, bothRequired] = some [] := by rfl
example : verdict [optionalToRequired] = some [⟨optionalToRequired, .missingKey⟩] := by rfl
