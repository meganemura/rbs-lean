import Rbs.ReaderSwap

open Rbs.ReaderSwap

example (T : Type) (a b : T) :
    Preserves "SingleEntry" "N" "D" (a, b) (b, a) :=
  (preserves_iff _ _ _ (by decide) ..).mpr rfl

example : ¬Preserves "SingleEntry" "N" "D" ("Symbol", "Global") ("Symbol", "Global") := by
  rw [preserves_iff _ _ _ (by decide)]
  decide +kernel

example : Preserves "SingleEntry" "N" "D" ("Symbol", "Symbol") ("Symbol", "Symbol") :=
  (concrete_iff _ _ _ (by decide) false ("Symbol", "Symbol")).mpr (.inr rfl)

example : ¬∀ (α : Type) (args : α × α),
    Preserves "SingleEntry" "N" "D" args (applyEdit false args) := by
  rw [universal_iff _ _ _ (by decide)]
  decide +kernel

example : possible ("Symbol", "Global") ("Global", "Symbol") = [true] := by decide +kernel
example : possible ("Symbol", "Global") ("Symbol", "Global") = [false] := by decide +kernel
example : possible ("Symbol", "Symbol") ("Symbol", "Symbol") = [false, true] := by decide +kernel
example : possible ("Symbol", "Global") ("Other", "Global") = [] := by decide +kernel
