import Rbs.TypeArguments

open Rbs.TypeArguments

example : read ([] : List (Slot Nat)) = [] := by rfl
example : read [⟨"A", false⟩, ⟨"B", true⟩, ⟨"C", false⟩] = ["A"] := by rfl
example : read [⟨"A", true⟩, ⟨"B", false⟩, ⟨"C", false⟩] = ["A", "B"] := by rfl
example : read [⟨"A", true⟩, ⟨"A", true⟩, ⟨"A", false⟩] = ["A", "A", "A"] := by rfl
example : ¬ Reachable [⟨"A", false⟩, ⟨"A", false⟩] := by
  rw [← arity_iff]
  decide +kernel
