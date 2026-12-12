import Rbs.TypeArgumentSpan
open Rbs.TypeArgumentSpan

example : slice "a🍀, tea".toList (project 1 4) (project 1 7) = "tea".toList := by decide +kernel
example : slice "🍀".toList 0 1 = ['🍀'] := by decide +kernel
example : project 95 1 = 95 ∧ project 95 8 = 102 := by decide +kernel
example : slice "a🍀, tea".toList 3 6 ≠ "tea".toList := by decide +kernel

example : slice (['#'] ++ "🍀, tea".toList ++ ['!']) (project 1 4) (project 1 7) =
    slice (['['] ++ "🍀, tea".toList ++ ['\n', ']']) 4 7 :=
  project_eq ['#'] _ ['!'] _ _ _ (by decide) (by decide) (by decide)
