import Rbs.BlockRepeat

open Rbs.BlockRepeat

example : (repeated 1).length = 1 := by
  simpa using repeated_length 1

example : (repeated 2).length = 2 := by
  simpa using repeated_length 2

example : inside 1 = outside 1 :=
  one_agrees

example : (inside 2).values = (outside 2).values :=
  two_values

example : (inside 2).events = [.key, .key] :=
  two_events

example : inside 2 ≠ outside 2 :=
  two_differs

example (n : Nat) : pureRun n = ⟨List.replicate n .cup, []⟩ :=
  pure_preserves n

example : inside 2 ≠ { inside 2 with events := [.key] } :=
  drop_one_fails
