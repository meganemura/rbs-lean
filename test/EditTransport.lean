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

-- The prefix includes a four-byte UTF-8 character. Replacing a CRLF
-- with LF changes offsets but leaves the call on the same line.
private def normalizeEnding : Replacement :=
  ⟨[240, 159, 141, 181, 10], [13, 10], [10], [95, 95]⟩

example : transport normalizeEnding 7 2 = some 6 := by decide
example : sourceLine (after normalizeEnding) 6 = sourceLine (before normalizeEnding) 7 :=
  transport_preserves_source_line normalizeEnding 7 2 6 (by decide) (by decide)

private def insertLine : Replacement :=
  ⟨[240, 159, 141, 181, 10], [], [10], [95, 95]⟩

example : slice (before insertLine) 5 2 = slice (after insertLine) 6 2 :=
  transport_preserves_bytes insertLine 5 2 6 (by decide)
example : sourceLine (before insertLine) 5 = 2 ∧ sourceLine (after insertLine) 6 = 3 := by decide
