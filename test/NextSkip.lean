import Rbs.NextSkip

open Rbs.NextSkip

example : after .skip = ⟨.empty, []⟩ :=
  skip_quiet

example : after .run = ⟨.cup, [.key]⟩ :=
  run_effect

example : before .skip = ⟨.empty, [.key]⟩ :=
  skip_hoist

example : after .skip ≠ before .skip :=
  skip_differs

example : after .run = before .run :=
  run_same

example (step : Step) : symbol step = match step with
  | .skip => ⟨.empty, []⟩
  | .run => ⟨.cup, []⟩ :=
  pure_preserves step

example : after .skip ≠ { after .skip with events := [.key] } :=
  added_event_fails
