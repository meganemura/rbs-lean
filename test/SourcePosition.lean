import Rbs.SourcePosition

open Rbs.SourcePosition

private def text := "Aé茶🍀Z".toList

example : column .scalar text = 5 := rfl
example : column .utf8 text = 11 := rfl
example : column .utf16 text = 6 := rfl

example : decode .utf8 text 6 = some 3 := rfl
example : decode .utf8 text 7 = none := rfl
example : decode .utf8 text 12 = none := rfl
example : decode .utf16 text 4 = none := rfl
example : decode .utf16 text 5 = some 4 := rfl

example : 4 ≤ text.length ∧ column .utf16 (text.take 4) = 5 :=
  (decode_iff .utf16 text 5 4).mp rfl
