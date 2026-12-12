import Rbs.ArithmeticLocal

open Rbs.Arithmetic

private def original : Method := ⟨none, .add .amount (.keywordOr 0)⟩
private def extracted : LocalMethod := ⟨none, .keywordOr 0, .add (.plain .amount) .read⟩

example (i : Input) : run original i = runLocal extracted i :=
  (extract_iff ..).mp (by decide) i

example (i : Input) : runLocal extracted i = run original i :=
  (inline_iff ..).mp (by decide) i

example (i : Input) :
    runLocal ⟨some 1, .keywordOr 4, .add .read .read⟩ i =
    run ⟨some 1, .add (.keywordOr 4) (.keywordOr 4)⟩ i := inlineLocal_correct .. |>.symm

example : run original ⟨0, none⟩ ≠ runLocal { extracted with init := .keywordOr 1 } ⟨0, none⟩ := by
  apply extract_witness
  decide
