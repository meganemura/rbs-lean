/-! `next` leaves the rest of a block iteration unrun.
An effect after `next` does not run on that iteration. Moving the
effect before `next` keeps the iteration's result and adds the event.
A pure expression adds no event on either side of `next`. -/
namespace Rbs.NextSkip

inductive Step where
  | skip
  | run
  deriving DecidableEq, Repr

inductive Event where
  | key
  deriving DecidableEq, Repr

inductive Value where
  | empty
  | cup
  deriving DecidableEq, Repr

structure Sample where
  value : Value
  events : List Event
  deriving DecidableEq, Repr

def after (step : Step) : Sample :=
  match step with
  | .skip => ⟨.empty, []⟩
  | .run => ⟨.cup, [.key]⟩

def before (step : Step) : Sample :=
  match step with
  | .skip => ⟨.empty, [.key]⟩
  | .run => ⟨.cup, [.key]⟩

def symbol (step : Step) : Sample :=
  match step with
  | .skip => ⟨.empty, []⟩
  | .run => ⟨.cup, []⟩

theorem skip_quiet : after .skip = ⟨.empty, []⟩ := rfl

theorem run_effect : after .run = ⟨.cup, [.key]⟩ := rfl

theorem skip_hoist : before .skip = ⟨.empty, [.key]⟩ := rfl

theorem skip_differs : after .skip ≠ before .skip := by
  decide

theorem run_same : after .run = before .run := by
  decide

theorem pure_preserves (step : Step) : symbol step = match step with
  | .skip => ⟨.empty, []⟩
  | .run => ⟨.cup, []⟩ := by
  cases step <;> rfl

theorem added_event_fails : after .skip ≠ { after .skip with events := [.key] } := by
  decide

end Rbs.NextSkip
