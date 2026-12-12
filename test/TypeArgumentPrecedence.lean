import Rbs.TypeArgumentPrecedence

open Rbs.TypeArgumentPrecedence

example : argumentRoute ⟨true, true, false⟩ = .terminalAssertion := by decide
example : argumentRoute ⟨false, true, true⟩ = .ordinaryFactory := by decide
example : interiorVisible ⟨false, true, false⟩ = true := by decide
example : interiorVisible ⟨false, true, true⟩ = false := by decide
example : outerAttached ⟨true, true, true⟩ = true := by decide
example : outerRead ⟨true, true, true⟩ = false := by decide
