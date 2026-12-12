import Rbs.PriceLookup

open Rbs.PriceLookup

private def discount : Rbs.Piecewise.Method := ⟨[(.lt, none)], some .amount⟩
private def seasonal : Rbs.Piecewise.Method := ⟨[(.le, none)], some .amount⟩

private def tree (last : Option Rbs.Piecewise.Method) := [
  Decl.mk "Discount" none (some discount),
  Decl.mk "Seasonal" (some "Discount") (some seasonal),
  Decl.mk "Holiday" (some "Seasonal") last]

example : (compile (tree none)).map (fun cs => (routes "Holiday" cs).map (·.2.owner)) =
    some ["Seasonal"] := by decide +kernel

example : (compile (tree none)).map (fun cs =>
    Rbs.GuardedPrice.witness .lt (candidates "Holiday" cs)) = some (some (0, 0)) := by decide +kernel

example : (compile (tree (some discount))).map (fun cs =>
    Rbs.GuardedPrice.witness .lt (candidates "Holiday" cs)) = some none := by decide +kernel

example : (compile (tree none).reverse).isNone := by decide +kernel
example : (compile (tree none ++ tree none)).isNone := by decide +kernel
