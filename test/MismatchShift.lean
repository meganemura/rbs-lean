import Rbs.MismatchShift

open Rbs.MismatchShift

example : judge 6 (6 + 1) "::String" "::String" "same" "same" = .kept :=
  string_shifts

example : judge 6 6 "::String" "::String" "same" "same" = .stale :=
  stale_string

example : before.line + 1 = after.line :=
  line_moves

example : callBefore + 1 = callAfter :=
  call_moves
