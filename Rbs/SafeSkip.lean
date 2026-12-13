import Rbs.SafeNavigation

/-! Conditional evaluation of an argument under safe navigation.
Hoisting the argument ahead of `&.` preserves the result and the trace
when the argument is pure. A nil receiver skips an effectful argument
in the original call and runs it after the hoist. -/
namespace Rbs.SafeSkip
open Rbs.IndexedOrAssign
open Rbs.SafeNavigation

inductive Event where
  | key
  deriving DecidableEq, Repr

inductive Mode where
  | absent
  | present
  deriving DecidableEq, Repr

abbrev Trace := List Event

-- A local receiver is already evaluated. The nil check keeps the trace.
def receiverOf (mode : Mode) : Run Trace Empty (Option Unit) :=
  fun state =>
    match mode with
    | .absent => (.ok none, state)
    | .present => (.ok (some ()), state)

def symbolArg : Run Trace Empty Unit := pureValue ()

def effectArg : Run Trace Empty Unit :=
  fun state => (.ok (), state ++ [.key])

def invoke : Unit → Unit → Run Trace Empty String :=
  fun _ _ => pureValue "cup"

def send (mode : Mode) (argument : Run Trace Empty Unit) :
    Send Trace Empty Unit Unit String where
  receiver := receiverOf mode
  argument := argument
  call := invoke

def original (mode : Mode) (argument : Run Trace Empty Unit) :
    Run Trace Empty (Option String) :=
  guarded (send mode argument)

def hoisted (mode : Mode) (argument : Run Trace Empty Unit) :
    Run Trace Empty (Option String) :=
  eager (send mode argument)

structure Seen where
  value : Option String
  events : Trace
  deriving DecidableEq

def see : Except Empty (Option String) × Trace → Seen
  | (.ok value, events) => ⟨value, events⟩
  | (.error empty, _) => nomatch empty

theorem symbol_is_quiet (mode : Mode) : QuietOnNil (send mode symbolArg) := by
  intro _ afterReceiver _
  exact ⟨(), rfl⟩

theorem symbol_preserves (mode : Mode) (state : Trace) :
    original mode symbolArg state = hoisted mode symbolArg state :=
  (eager_iff (send mode symbolArg)).mpr (symbol_is_quiet mode) state

theorem absent_skips (state : Trace) :
    original .absent effectArg state = (.ok none, state) := by
  simp [original, guarded, send, receiverOf, followedBy, pureValue]

theorem forced_absent (state : Trace) :
    hoisted .absent effectArg state = (.ok none, state ++ [.key]) := by
  simp [hoisted, eager, send, receiverOf, effectArg, followedBy, pureValue]

theorem absent_events_differ (state : Trace) :
    original .absent effectArg state ≠ hoisted .absent effectArg state := by
  intro same
  have := congrArg Prod.snd same
  simp [absent_skips, forced_absent] at this

theorem present_effect_preserves (state : Trace) :
    original .present effectArg state = hoisted .present effectArg state := by
  simp [original, hoisted, guarded, eager, send, receiverOf, effectArg, invoke,
    followedBy, pureValue]

theorem effect_not_quiet : ¬ QuietOnNil (send .absent effectArg) := by
  intro quiet
  have nil : (send .absent effectArg).receiver [] = (.ok none, []) := by
    simp [send, receiverOf]
  obtain ⟨_, step⟩ := quiet [] [] nil
  simp [send, effectArg] at step

theorem effect_not_preserved :
    ¬ (∀ state, original .absent effectArg state = hoisted .absent effectArg state) := by
  intro same
  exact absent_events_differ [] (same [])

end Rbs.SafeSkip
