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

private def narrow : Overload := ⟨literal (.integer 1), str⟩
private def broad : Overload := ⟨int, int⟩

example : Spec [narrow, broad] [broad, narrow] := of_perm (List.Perm.swap _ _ [])
example : Spec [broad, narrow] [narrow, broad] := of_perm (List.Perm.swap _ _ [])

-- At argument 1 both completions are permitted, even when the narrow
-- branch comes first. At argument 2 the literal rule does not apply.
example : Yields [narrow, broad] (.scalar (.integer 1)) (.scalar (.string "example")) := by decide
example : Yields [narrow, broad] (.scalar (.integer 1)) (.scalar (.integer 7)) := by decide
example : ¬ Yields [narrow, broad] (.scalar (.integer 2)) (.scalar (.string "example")) := by decide

-- First-match substitution fails in both directions for the same swap.
example : Policy.witness .first .first [narrow, broad] [broad, narrow] =
    some (.result (.scalar (.integer 1)) (.scalar (.string ""))) := by rfl
example : Policy.witness .first .first [broad, narrow] [narrow, broad] =
    some (.result (.scalar (.integer 1)) (.scalar (.integer 0))) := by rfl
example : Policy.witness .union .first [narrow, broad] [narrow, broad] =
    some (.result (.scalar (.integer 1)) (.scalar (.integer 0))) := by rfl
example : Policy.witness .union .first added added = none := by rfl
-- Overlap is safe in this order because the first result includes every other one.
private def inclusive : Overload := ⟨int, both⟩
example : Policy.witness .union .first [inclusive, narrow] [inclusive, narrow] = none := by rfl
