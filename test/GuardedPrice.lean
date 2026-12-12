import Rbs.GuardedPrice

open Rbs.GuardedPrice

private def discount : Rbs.Piecewise.Method :=
  ⟨[(.lt, none), (.eq, some (.literal 0))], some (.add .amount (.literal 1))⟩

private def seasonal : Rbs.Piecewise.Method :=
  ⟨[(.le, none)], some .amount⟩

example : Safe .lt [discount] := (witness_none_iff ..).mp (by decide +kernel)
example : witness .lt [discount, seasonal] = some (1, 0) := by decide +kernel
example : witness .lt [seasonal, discount] = some (0, 0) := by decide +kernel
example : Safe .le [discount, seasonal] := (witness_none_iff ..).mp (by decide +kernel)

example (r : Bool) (n : Int) (h : Rbs.Piecewise.holds .le n = false) :
    Rbs.Piecewise.run (if r then discount else seasonal) n ≠ none :=
  dispatch_safe (guard := .le) (methods := [discount, seasonal]) (by decide +kernel)
    (fun (b : Bool) _ => if b then discount else seasonal)
    (by intro b _ _; cases b <;> simp) r n h
