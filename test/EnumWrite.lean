import Rbs.EnumWrite

open Rbs.EnumWrite

private def known := ["paid", "open"]
private def reader : Rbs.Reader.Domain :=
  ⟨false, .union (.literal (.string "paid")) (.literal (.string "open"))⟩
private def narrow : Rbs.Reader.Domain := ⟨true, .literal (.string "paid")⟩
private def nullable : Rbs.Reader.Domain := { reader with nullable := true }

example : Spec known (.literals known) reader := (witness_none_iff _ _ _).mp (by rfl)
example : witness known .anyString reader = some "unmapped" := by rfl
example : decode known "unmapped" = .nilValue := by rfl
example : Spec known .anyString nullable := (witness_none_iff _ _ _).mp (by rfl)
example : witness known .anyString narrow = some "open" := by rfl
example : witness known (.literals ["paid"]) narrow = none := by rfl
example : decode known "open" = .scalar (.string "open") := by rfl
example : witness ["unmapped"] .anyString reader = some "xxxxxxxxx" := by rfl

-- A finite enumeration always leaves an unknown string.
example (labels : List String) : ¬ Spec labels .anyString reader := by
  rw [unrestricted_iff]
  exact fun h => Bool.false_ne_true h.1
