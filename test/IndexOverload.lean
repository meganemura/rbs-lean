import Rbs.IndexOverload

open Rbs.IndexOverload

example : select [.index] = some .index := by decide
example : select [.range] = some .range := by decide
example : select [.range, .range] = some .range := by decide
example : select [.index, .range] = none := by decide
example : select [] = none := by decide
example : result (select [.index]) = result (select [.range]) := by decide
example : result (select [.index, .range]) = .untyped := by decide
