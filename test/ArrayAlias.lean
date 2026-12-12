import Rbs.ArrayAlias

open Rbs Rbs.Reader Rbs.ArrayAlias

private def int : Domain := ⟨false, .integer⟩
private def wide : Domain := ⟨false, .union .integer .string⟩

example : check true int int int = true ∧ check true int wide wide = false ∧
    check false int wide wide = true := by decide +kernel

-- A narrow upper bound or an invalid argument still fails for a copy.
example : check false int wide int = false ∧ check false wide int wide = false := by decide +kernel

example : Tuple.miss wide int = some (.scalar (.string "")) := by rfl
example : Reader.Accepts wide (.scalar (.string "")) ∧
    ∀ xs, GenericArray.Fits int xs →
      ¬GenericArray.Fits int (original true xs (.scalar (.string ""))) :=
  shared_witness (by rfl)
