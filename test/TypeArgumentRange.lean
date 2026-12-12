import Rbs.TypeArgumentRange

open Rbs.TypeArgumentOwner Rbs.TypeArgumentRange

def send : Selector := ⟨"send", [0, 1], 2⟩
def opener : Frame := ⟨[0], 1, 1⟩
def quotedFrame : Frame := ⟨[0], 1, 3⟩

example : send ∉ eligible [opener] [send] :=
  past_end _ _ opener _ (by simp) (by decide) (by decide)

example : names 2 (eligible [quotedFrame] [send]) = ["send"] := by decide
