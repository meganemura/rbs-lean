import Rbs.BoundStages

open Rbs.BoundStages Rbs.Reader

private def i : Domain := ⟨false, .integer⟩
private def s : Domain := ⟨false, .string⟩

example : fits (operand false .first i s) s = false := by decide +kernel
example : fits (operand false .second i s) s = false := by decide +kernel
example : fits (operand true .first i s) s = false := by decide +kernel
example : fits (operand true .second i s) s = true := by decide +kernel
example : fits (operand true .first i s) i = true ∧ fits (operand true .second i s) i = false :=
  by decide +kernel
