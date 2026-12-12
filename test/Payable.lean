import Rbs.ArithmeticLocal

-- Integer result equality for Invoice#payable. File binding is checked by the replay tool.
namespace PriceCertificate
open Rbs.Arithmetic

-- original Ruby SHA-256 dc2dc83c563ce1b9dd38f658d1b1b4f7e08273edf84aa5bafeafa610dce0983f
-- original RBS SHA-256 768724e0c3b20347963699f1eac0c1aea55614c9ee7974e8fcf5e11899ed3698
def original : Method := ⟨none, (.add .amount (.keywordOr 0))⟩
def originalResult := run original
theorem originalCorrect (i : Input) : run original i = originalResult i := rfl

-- edited Ruby SHA-256 25e0b2b50197e4ca22ca711a36336ef5580fdefa6c5e88db5ddf8bb5c653e3f9
-- edited RBS SHA-256 768724e0c3b20347963699f1eac0c1aea55614c9ee7974e8fcf5e11899ed3698
def editedLocal : LocalMethod := ⟨none, (.keywordOr 0), (.add (.plain .amount) .read)⟩
def edited : Method := inlineLocal editedLocal
def editedResult := runLocal editedLocal
theorem editedCorrect (i : Input) : run edited i = editedResult i := inlineLocal_correct _ _

theorem checked : witness original edited = none := by decide +kernel

theorem preserves (c : Rbs.Binding.Call) (h : Rbs.CallShape.Calls (contract "tax") c) :
    ∃ i, c = call "tax" i ∧ originalResult i = editedResult i := by
  obtain ⟨i, origin, same⟩ := (agreement_iff "tax" original edited).mp checked c h
  exact ⟨i, origin, (originalCorrect i).symm.trans (same.trans (editedCorrect i))⟩

end PriceCertificate
