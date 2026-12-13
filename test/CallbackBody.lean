import Rbs.CallbackBody

open Rbs.CallbackBody
open Rbs.Tuple

example : runBody .returned seen = (marked, .ok "returned") :=
  body_marks_both

example : judge .raised .returned = .different :=
  raised_is_not_returned

example : cleanupRun guard 0 origin (some "c") (consumer .returned) () (fun _ => false) =
    ((), (restored, .completed (.ok "returned"))) :=
  returning_cleanup
