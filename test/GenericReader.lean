import Rbs.GenericReader

open Rbs.GenericReader

private def name : Rbs.GenericReader.Reader := ⟨"SingleEntry", ["N", "D"], "N"⟩
private def global := ["Symbol", "Global"]

example : Spec name "SingleEntry" global 0 "Symbol" :=
  (instantiate_iff ..).mp (by decide +kernel)

example : instantiate {name with result := "D"} "SingleEntry" global = some (1, "Global") := by
  decide +kernel

example : instantiate name "Other" global = none := by decide +kernel
example : instantiate name "SingleEntry" ["Symbol"] = none := by decide +kernel

example (T : Type) (n d : T) (P : T → Prop) :
    instantiate name "SingleEntry" ([n, d].map P) = some (0, P n) := by
  rw [interpret]
  rfl
