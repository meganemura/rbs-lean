import Rbs.BoundRecovery

open Rbs.BoundRecovery Rbs.Reader

private def i : Domain := ⟨false, .integer⟩
private def s : Domain := ⟨false, .string⟩

-- Two successes after recovery. Only one raw second constraint holds.
example : fits i (raw .previous i) = true ∧
    proceeds (operand true .previous s i) i = true ∧
    evidence (operand true .previous s i) i = none := by decide +kernel

example : fits s (raw .previous i) = false ∧
    proceeds (operand true .previous s i) s = true ∧
    evidence (operand true .previous s i) s = none := by decide +kernel

-- The fixed second constraint remains decidable after an invalid prefix.
example : evidence (operand true (.fixed s) s i) s = some true ∧
    evidence (operand true (.fixed s) s i) i = some false := by decide +kernel

example : ¬ Valid (.fixed s) s i s :=
  (gap_iff _ _ _ _ (by decide +kernel)).mpr (by decide +kernel)
