import Rbs.MismatchGap

open Rbs.MismatchGap

example : judge diagnosticLine diagnosticLine "same" "same" = .stayed :=
  diagnostic_stays

example : judge diagnosticLine movedLine "same" "same" = .moved :=
  reading_a_move

example : callBefore + 1 = callAfter :=
  call_moves

example : diagnosticLine ≠ callAfter :=
  not_the_call
