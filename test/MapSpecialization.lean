import Rbs.MapSpecialization

open Rbs.MapSpecialization

private def first := specialize (.generic "::Range" (.named "::Integer")) (.named "::String")
private def second := specialize (.named "::Integer") (.named "::String")

example : first.result = second.result := by decide
example : first.blockResult = second.blockResult := by decide
example : first.blockArgument ≠ second.blockArgument := by decide
example : first ≠ second := by decide
example : (specialize (.named "::String") (.named "::Integer")).result =
    .generic "::Array" (.named "::Integer") := rfl
