import Rbs.TypeArgumentGuard

open Rbs.TypeArgumentOwner Rbs.TypeArgumentGuard

def factory : Factory := ⟨[0], 1, 3⟩
def inner : Selector := ⟨"inner", [0, 0], 2⟩
def sibling : Selector := ⟨"sibling", [1], 2⟩

example : inner ∉ guardedOwners 2 [factory] [inner, sibling] := by
  exact hidden_interior 2 [factory] [inner, sibling] factory inner (by simp) (by decide) (by decide) (by decide)

example : names 2 (eligible [factory] [inner, sibling]) = ["sibling"] := by decide

example : ⟨"last", [0, 0], 3⟩ ∈ eligible [factory] [⟨"last", [0, 0], 3⟩] := by
  exact boundary_eligible factory _ _ (by simp) (Or.inr (by decide))
