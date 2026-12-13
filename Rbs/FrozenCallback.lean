import Rbs.Tuple

/-! A callback that freezes the array is observed before cleanup uses
that fact. A frozen array is not restored. -/
namespace Rbs.FrozenCallback
open Tuple

def seen : List (Option String) := [some "c", some "c"]

def origin : List (Option String) := [some "a", some "b"]

inductive Verdict where
  | kept
  | restored
  deriving DecidableEq, Repr

/-- `observedFrozen` is what the body did when run on its own. -/
def judge (observedFrozen : Bool) : Verdict :=
  if observedFrozen then .kept else .restored

def guard : Guarded where
  normal := { writes := [1, 0], read := 0 }
  prefixWrites := [1]

def consumer : Consumer String Unit String String :=
  fun items _ state => (items, state, .ok "returned")

def raising : Consumer String Unit String String :=
  fun items _ state => (items, state, .error "consumer")

theorem seen_before_the_body :
    commit origin guard.normal.writes (some "c") = seen := by
  decide

theorem frozen_keeps :
    (finish 0 (some "a") true seen (.ok "returned") : List (Option String) × Exit String String) =
      (seen, .frozen none) := by
  simp [finish]

theorem frozen_keeps_the_error :
    (finish 0 (some "a") true seen (.error (some "consumer")) : List (Option String) × Exit String String) =
      (seen, .frozen (some (some "consumer"))) := by
  simp [finish]

theorem writable_restores :
    (finish 0 (some "a") false seen (.ok "returned") : List (Option String) × Exit String String) =
      ([some "a", some "c"], .completed (.ok "returned")) := by
  simp [finish, seen]

theorem frozen_cleanup :
    cleanupRun guard 0 origin (some "c") consumer () (fun _ => true) =
      ((), (seen, .frozen none)) := by
  simp [cleanupRun, pendingConsumer, guardedRun, trace, deliver, finish, commit,
    guard, origin, consumer, seen]

theorem raised_and_frozen :
    cleanupRun guard 0 origin (some "c") raising () (fun _ => true) =
      ((), (seen, .frozen (some (some "consumer")))) := by
  simp [cleanupRun, pendingConsumer, guardedRun, trace, deliver, finish, commit,
    guard, origin, raising, seen]

theorem frozen_is_not_restored : judge true = .kept := by
  decide

theorem open_array_restores : judge false = .restored := by
  decide

end Rbs.FrozenCallback
