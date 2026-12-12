import Rbs.TypeArgumentHeader

open Rbs.TypeArgumentOwner Rbs.TypeArgumentHeader

def header : Scope := ⟨[0], some 4⟩
def defaultValue : Selector := ⟨"default", [0, 0], 4⟩
def body : Selector := ⟨"body", [1], 4⟩

example : names 4 (eligible [header] [defaultValue, body]) = ["body"] := by decide
example : defaultValue ∉ eligible [⟨[0, 0], none⟩] [defaultValue] :=
  whole_header ⟨[0, 0], none⟩ _ _ _ (by simp) (by decide) (by rfl)
example : defaultValue ∈ eligible [⟨[0], some 5⟩] [defaultValue] :=
  other_line _ _ _ _ (by simp) (by decide)
