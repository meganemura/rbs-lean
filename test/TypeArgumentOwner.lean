import Rbs.TypeArgumentOwner

open Rbs.TypeArgumentOwner

def nested : List Selector :=
  [⟨"outer", [0], 1⟩, ⟨"inner", [0, 0], 1⟩, ⟨"sibling", [1], 1⟩]

example : names 1 nested = ["outer", "sibling"] := by decide
example : names 2 nested = [] := by decide
example : preserves 1 2 nested [⟨"outer", [0], 2⟩, ⟨"sibling", [1], 2⟩] = true := by decide
example : preserves 1 1 nested [⟨"outer", [0], 1⟩] = false := by decide
