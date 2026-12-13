import Rbs.TypeArgumentPlace

open Rbs.TypeArgumentPlace Rbs.TypeArgumentInventory

example : ¬ (["229", "229"]).Nodup :=
  duplicate_place "229"

example : judge placeCallsBefore placeCallsAfter placeLinks placeRowsBefore placeRowsAfter = .preserved :=
  places_preserved

example : judge placeCallsBefore placeCallsAfter [(movedBefore, movedAfter)] placeRowsBefore placeRowsAfter =
    .coverage :=
  one_selector

example : judge placeCallsBefore placeCallsAfter placeLinks placeRowsBefore exchangedAfter =
    .different movedBefore movedAfter (some ["String"]) (some ["Symbol"]) :=
  exchanged_arguments
