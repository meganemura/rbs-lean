import Rbs.StaticCall

open Rbs.Method Rbs.StaticCall

private def int : Rbs.Reader.Domain := ⟨false, .integer⟩
private def str : Rbs.Reader.Domain := ⟨false, .string⟩
private def both : Rbs.Reader.Domain := ⟨false, .union .integer .string⟩
private def one := literal (.integer 1)
private def two := literal (.integer 2)
private def choice : Contract := [⟨one, str⟩, ⟨int, int⟩]
private def disjoint : Contract := [⟨one, str⟩, ⟨two, int⟩]

example : check choice one str = .accepted 0 := by rfl
example : check choice int str = .rejected 1 (.integer 0) := by rfl
example : check choice int int = .accepted 1 := by rfl
example : check choice one int = .rejected 0 (.string "s") := by rfl
example : check choice one both = .accepted 0 := by rfl
example : check choice int both = .accepted 1 := by rfl
example : check disjoint int both = .noMatch := by rfl
example : check disjoint two int = .accepted 1 := by rfl

-- Each literal separately fits one clause, but neither clause accepts
-- the whole union of those two expression types.
private def either : Rbs.Reader.Domain := ⟨false, .union one.scalar two.scalar⟩
example : check disjoint either both = .noMatch := by rfl
example : check [⟨int, { str with nullable := true }⟩] one str = .rejected 0 .nilValue := by rfl

-- Widening can choose a later clause and can drop the call entirely.
example : ∀ v, Rbs.Reader.Accepts one v → Rbs.Reader.Accepts int v :=
  (Rbs.Reader.inclusion_iff one int).mp (by rfl)
example : choose choice one = some (⟨one, str⟩, 0) := by rfl
example : choose choice int = some (⟨int, int⟩, 1) := by rfl
example : choose choice both = none := by rfl
example : choose choice.reverse one = some (⟨int, int⟩, 0) := by rfl
example : choose choice.reverse int = some (⟨int, int⟩, 0) := by rfl
