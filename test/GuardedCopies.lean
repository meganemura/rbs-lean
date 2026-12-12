import Rbs.GuardedCopies

open Rbs.GuardedCopies

private def discount : Rbs.Piecewise.Method := ⟨[(.lt, none)], some .amount⟩
private def flow (name : String) : Flow ["n", "other"] :=
  ⟨⟨0, by decide⟩, [("saved", "n"), ("n", "other")], name⟩

example : Safe (flow "saved") .lt [discount] :=
  (witness_none_iff (f := flow "saved") (i := ⟨0, by decide⟩) (by unfold Source; decide +kernel) ..).mp (by decide +kernel)

example : ¬Safe (flow "n") .lt [discount] := by
  rw [← witness_none_iff (f := flow "n") (i := ⟨1, by decide⟩) (by unfold Source; decide +kernel)]
  decide +kernel

example : witness (flow "n") ⟨1, by decide⟩ .lt [discount] = some (0, -1) := by decide +kernel
example : List.ofFn (inputs (size := 2) 1 .lt (-1)) = [0, -1] := by decide +kernel
