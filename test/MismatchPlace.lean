import Rbs.MismatchPlace

open Rbs.MismatchPlace

example : judge definitionPlace callPlace "same" "same" = .elsewhere :=
  placed_on_call

example : judge definitionPlace definitionPlace "same" "same" = .onDefinition :=
  marked_definition

example : definitionPlace.line ≠ callPlace.line :=
  different_lines
