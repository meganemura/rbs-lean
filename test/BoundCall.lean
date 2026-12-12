import Rbs.BoundCall

open Rbs.BoundCall Rbs.Reader

private def i : Domain := ⟨false, .integer⟩
private def s : Domain := ⟨false, .string⟩
private def either : Domain := ⟨false, .union .integer .string⟩

example : judge .first [i, s, s] = .mismatch ∧ judge .second [i, s, s] = .accepted :=
  by decide +kernel
example : judge .first [i, s, i] = .accepted ∧ judge .second [i, s, i] = .mismatch :=
  by decide +kernel
example : judge (.fixed either) [i, s, i] = .accepted := by decide +kernel
example : judge .second [] = .tooFew ∧ judge .second [i, s, i, s] = .tooMany :=
  by decide +kernel
