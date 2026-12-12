import Rbs.Piecewise

open Rbs.Piecewise

private def price : Method :=
  ⟨[(.lt, none), (.eq, some (.literal 0))], some (.add .amount (.literal 1))⟩

example (n : Int) (h : n ≥ 0) : run price n ≠ none :=
  (nonnegative_iff price).mp (by decide +kernel) n h

example (n : Int) : run price n = none ↔ n < 0 := by
  rw [← nil_iff]
  have eq : nilSigns price = [.negative] := by decide +kernel
  rw [eq]
  simp [sign]
  grind

example : witness price { price with guards := [(.le, none)] } = some 0 := by decide +kernel
example : witness price { price with guards := [(.le, some (.literal 0))] } = some (-1) := by decide +kernel
example : Same price { price with guards := price.guards.reverse } :=
  (witness_none_iff ..).mp (by decide +kernel)
