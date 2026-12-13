/-! A block can run its body once per element.
An effectful body therefore appends one event per run. A pure value
computed once contributes no events, however many times it is read. -/
namespace Rbs.BlockRepeat

inductive Event where
  | key
  deriving DecidableEq, Repr

inductive Value where
  | cup
  deriving DecidableEq, Repr

structure Sample where
  values : List Value
  events : List Event
  deriving DecidableEq, Repr

def repeated : Nat → List Event
  | 0 => []
  | n + 1 => repeated n ++ [.key]

theorem repeated_length (n : Nat) : (repeated n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeated, ih]

def inside (n : Nat) : Sample :=
  ⟨List.replicate n .cup, repeated n⟩

def outside (n : Nat) : Sample :=
  ⟨List.replicate n .cup, [.key]⟩

def pureRun (n : Nat) : Sample :=
  ⟨List.replicate n .cup, []⟩

theorem one_agrees : inside 1 = outside 1 := by
  decide

theorem two_values : (inside 2).values = (outside 2).values := by
  decide

theorem two_events : (inside 2).events = [.key, .key] := by
  decide

theorem two_differs : inside 2 ≠ outside 2 := by
  decide

theorem pure_preserves (n : Nat) : pureRun n = ⟨List.replicate n .cup, []⟩ :=
  rfl

theorem drop_one_fails : inside 2 ≠ { inside 2 with events := [.key] } := by
  decide

end Rbs.BlockRepeat
