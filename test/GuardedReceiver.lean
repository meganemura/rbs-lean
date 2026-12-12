import Rbs.GuardedReceiver

open Rbs.GuardedReceiver

private def receivers := ["first", "second"]
private def assignments (read : String) : Rbs.OriginEdit.Program :=
  ⟨[("saved", "first"), ("first", "second")], [read]⟩

private def discount : Rbs.Piecewise.Method := ⟨[(.lt, none)], some .amount⟩
private def special : Rbs.Piecewise.Method := ⟨[(.le, none)], some .amount⟩
private def group (r : Fin receivers.length) := if r.val == 0 then [discount] else [special]
private def flow : Rbs.GuardedCopies.Flow ["n"] := ⟨⟨0, by decide⟩, [], "n"⟩

example : Safe receivers (assignments "saved") group flow .lt := by
  apply (witness_none_iff (p := assignments "saved") (r := ⟨0, by decide⟩) (ms := [discount])
    (i := ⟨0, by decide⟩) (groups := group) (f := flow) (rs := receivers)
    (by rfl) (by rfl) .lt).mp
  decide +kernel

example : ¬Safe receivers (assignments "first") group flow .lt := by
  rw [← witness_none_iff (p := assignments "first") (r := ⟨1, by decide⟩) (ms := [special])
    (i := ⟨0, by decide⟩) (groups := group) (f := flow) (rs := receivers)
    (by rfl) (by rfl)]
  decide +kernel
