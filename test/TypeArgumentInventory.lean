import Rbs.TypeArgumentInventory

open Rbs.TypeArgumentInventory

example : judge roundCalls roundCalls roundLinks roundRows roundRows = .preserved :=
  round_preserved

example : judge roundCalls roundCalls [("use", "use")] roundRows roundRows = .coverage :=
  dropped_pick

example : judge roundCalls roundCalls roundLinks roundRows reusedRows =
    .different "pick" "pick" (some ["String"]) none :=
  reused_pick

example : judge roundCalls otherCalls roundLinks roundRows roundRows = .coverage :=
  other_program

example : judge roundCalls roundCalls crossedLinks roundRows roundRows = .correspondence :=
  crossed_identities
