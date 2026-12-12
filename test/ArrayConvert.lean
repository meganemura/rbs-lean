import Rbs.ArrayConvert

open Rbs.ArrayConvert Rbs.Reader

private def s : Domain := ⟨false, .string⟩
private def i : Domain := ⟨false, .integer⟩

example : check (.array i) (some i) = true ∧ check (.array i) none = false := by decide +kernel
example : check (.array s) (some i) = false ∧ check (.scalar s) (some s) = false := by decide +kernel
example : check (.array s) (some ⟨true, .string⟩) = true := by decide +kernel
example : check (.array ⟨true, .string⟩) (some s) = false := by decide +kernel
example : witness (.array ⟨true, .string⟩) s = some (.array [.nilValue]) := by rfl
