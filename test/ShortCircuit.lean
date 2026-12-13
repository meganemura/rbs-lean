import Rbs.ShortCircuit

open Rbs.ShortCircuit

example (operand : Operand) (state : Trace) :
    original .and false operand state = (.stop false, state) :=
  and_false_skips operand state

example (state : Trace) :
    hoisted .and false .effect state = (.stop false, state ++ [.key]) :=
  and_false_hoisted state

example (state : Trace) :
    original .and false .effect state ≠ hoisted .and false .effect state :=
  and_false_differs state

example (state : Trace) :
    original .and true .effect state = hoisted .and true .effect state :=
  and_true_effect state

example (operand : Operand) (state : Trace) :
    original .or true operand state = (.stop true, state) :=
  or_true_skips operand state

example (state : Trace) :
    hoisted .or true .effect state = (.stop true, state ++ [.key]) :=
  or_true_hoisted state

example (state : Trace) :
    original .or true .effect state ≠ hoisted .or true .effect state :=
  or_true_differs state

example (state : Trace) :
    original .or false .effect state = hoisted .or false .effect state :=
  or_false_effect state

example (op : Op) (flag : Bool) (state : Trace) :
    original op flag .pure state = hoisted op flag .pure state :=
  pure_preserves op flag state

example :
    ¬ (∀ state, original .and false .effect state = hoisted .and false .effect state) :=
  effect_not_preserved
