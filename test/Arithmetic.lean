import Rbs.Arithmetic

open Rbs.Arithmetic

private def invoice : Method := ⟨none, .add .amount (.keywordOr 0)⟩
private def estimate : Method := ⟨none, .amount⟩

example : witness invoice estimate = some ⟨0, some (some 1)⟩ := by decide
example : run invoice ⟨-100, some (some 7)⟩ = -93 := by decide
example : run ⟨some 5, .keywordOr 3⟩ ⟨0, some (some 0)⟩ = 0 := by decide
example : witness invoice { invoice with defaultValue := some 1 } = some ⟨0, none⟩ := by decide
example : Same invoice ⟨some 0, .add (.keywordOr 0) .amount⟩ := (witness_none_iff ..).mp (by decide)
example : witness ⟨some 0, .keywordOr 0⟩ ⟨some 0, .keywordOr 7⟩ = some ⟨0, some none⟩ := by decide
