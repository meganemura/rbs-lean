import Rbs.Method
open Rbs.Method
private def int : Rbs.Reader.Domain := ⟨false, .integer⟩
private def str : Rbs.Reader.Domain := ⟨false, .string⟩
private def maybe : Rbs.Reader.Domain := ⟨true, .string⟩
private def both : Rbs.Reader.Domain := ⟨false, .union .integer .string⟩
private def old : Contract := [⟨int, int⟩]
private def added : Contract := [⟨int, int⟩, ⟨str, str⟩]
private def flat : Contract := [⟨both, both⟩]
private def swapped : Contract := [⟨int, str⟩, ⟨str, int⟩]

example : Spec added old := (witness_none_iff _ _).mp (by rfl)
example : witness old added = some (.argument (.scalar (.string ""))) := by rfl
example : Spec added flat := (witness_none_iff _ _).mp (by rfl)
example : witness flat added = some (.result (.scalar (.integer 0)) (.scalar (.string ""))) := by rfl
example : witness swapped added = witness flat added := by rfl

example : Spec [⟨maybe, str⟩] [⟨str, maybe⟩] := (singleton_iff _ _).mpr ⟨rfl, rfl⟩
example : witness [⟨str, str⟩] [⟨maybe, str⟩] = some (.argument .nilValue) := by rfl
example : witness [⟨str, maybe⟩] [⟨str, str⟩] =
    some (.result (.scalar (.string "")) .nilValue) := by rfl

-- If alternatives overlap the union of results is intentional.
example : Spec [⟨str, both⟩] [⟨str, str⟩, ⟨str, int⟩] := (witness_none_iff _ _).mp (by rfl)
example : Spec [⟨str, int⟩, ⟨str, str⟩] [⟨str, both⟩] := (witness_none_iff _ _).mp (by rfl)
