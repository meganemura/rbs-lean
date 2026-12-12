import Rbs.EditTransport

open Rbs.EditTransport

private def replaceMiddle : Replacement := ⟨[1, 2], [3], [4, 5, 6], [7, 8]⟩
private def insertMiddle : Replacement := ⟨[1, 2], [], [3, 4], [5, 6]⟩

example : transport replaceMiddle 0 2 = some 0 := by decide
example : transport replaceMiddle 3 2 = some 5 := by decide
example : transport replaceMiddle 3 3 = none := by decide
example : transport replaceMiddle 2 1 = none := by decide
example : transport insertMiddle 1 2 = none := by decide
example : transport insertMiddle 2 2 = some 4 := by decide
