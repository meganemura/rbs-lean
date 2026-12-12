import Rbs.StaticEdit

open Rbs.Method Rbs.StaticEdit
private def one := literal (.integer 1)
private def int : Rbs.Reader.Domain := ⟨false, .integer⟩
private def str : Rbs.Reader.Domain := ⟨false, .string⟩
private def both : Rbs.Reader.Domain := ⟨false, .union .integer .string⟩
private def choice : Contract := [⟨one, str⟩, ⟨int, int⟩]

-- One consumer accepts both calls, but the former String result is lost.
example : Fits choice one both := (fits_iff _ _ _).mpr ⟨0, rfl⟩
example : Fits choice int both := (fits_iff _ _ _).mpr ⟨1, rfl⟩
example : Rbs.StaticEdit.compare choice one int = some (0, .rejected 1 (.integer 0)) := by rfl
example : Rbs.StaticEdit.compare choice int one = some (1, .rejected 0 (.string "s")) := by rfl

-- The index can change while preserving every consumer.
example : Preserves [⟨one, str⟩, ⟨int, str⟩] one int := (preserves_iff _ _ _).mp ⟨0, 1, rfl⟩
example : Preserves [⟨one, both⟩, ⟨int, int⟩] one int := (preserves_iff _ _ _).mp ⟨0, 1, rfl⟩
example : Rbs.StaticEdit.compare choice one str = some (0, .noMatch) := by rfl
example : Rbs.StaticEdit.compare choice str one = none := by rfl
example : ¬ Preserves choice str one := fun h => (no_baseline_iff choice str one).mp rfl h.1
