import Rbs.SafeSkip

open Rbs.SafeNavigation
open Rbs.SafeSkip

example (mode : Mode) (state : Trace) :
    original mode symbolArg state = hoisted mode symbolArg state :=
  symbol_preserves mode state

example (state : Trace) :
    original .absent effectArg state = (.ok none, state) :=
  absent_skips state

example (state : Trace) :
    hoisted .absent effectArg state = (.ok none, state ++ [.key]) :=
  forced_absent state

example (state : Trace) :
    original .absent effectArg state ≠ hoisted .absent effectArg state :=
  absent_events_differ state

example (state : Trace) :
    original .present effectArg state = hoisted .present effectArg state :=
  present_effect_preserves state

example : ¬ QuietOnNil (send .absent effectArg) :=
  effect_not_quiet

example : ¬ (∀ state, original .absent effectArg state = hoisted .absent effectArg state) :=
  effect_not_preserved
