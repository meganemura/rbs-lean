import Rbs.LengthGuard

open Rbs.LengthGuard

example : judge 1 1 = .unreachable :=
  guard_covers_the_store

example : judge 0 1 = .reachable :=
  empty_reaches_the_open_store

example : needed 1 = 1 := by
  decide
