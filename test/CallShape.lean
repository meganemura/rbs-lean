import Rbs.CallShape

open Rbs.CallShape

private def original : Contract :=
  ⟨⟨false, false, .string⟩, "name", ⟨false, false, .string⟩, ⟨false, .string⟩⟩

example : Spec { original with positional := ⟨false, true, .string⟩ } original := by
  rw [← witness_none_iff]
  rfl

example : ¬ Spec { original with name := "label" } original := by
  rw [spec_iff]
  exact fun h => (by decide : "name" ≠ "label") h.1

example : (witness { original with result := ⟨true, .string⟩ } original).bind Witness.result =
    some .nilValue := rfl

-- A literal default outside the declared domain can break the bridge.
private def invalid : Rbs.Binding.Signature :=
  ⟨⟨⟨false, .string⟩, some .nilValue⟩, "name", ⟨⟨false, .string⟩, some (.scalar (.string ""))⟩⟩

example : Calls (fromBinding invalid original.result) ⟨none, none⟩ := by
  exact ⟨rfl, rfl, fun _ _ h => nomatch h⟩
example : Rbs.Binding.bind invalid ⟨none, none⟩ = none := by decide
