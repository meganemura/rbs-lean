import Rbs.Tuple

/-! The callback is a Ruby method of its own. Its array and exit are
observed before that record is used as the shared callback. -/
namespace Rbs.CallbackBody
open Tuple

inductive Exit where
  | returned
  | raised
  deriving DecidableEq, Repr

inductive Verdict where
  | shared
  | different
  deriving DecidableEq, Repr

/-- `claimed` is the exit an inventory says this body produced. -/
def judge (observed claimed : Exit) : Verdict :=
  if observed == claimed then .shared else .different

def runBody (exit : Exit) (items : List (Option String)) :
    List (Option String) × Except String String :=
  let written := (items.set 0 (some "temporary")).set 1 (some "persistent")
  match exit with
  | .returned => (written, .ok "returned")
  | .raised => (written, .error "consumer")

def consumer (exit : Exit) : Consumer String Unit String String :=
  fun items _ state =>
    let (written, outcome) := runBody exit items
    (written, state, outcome)

def guard : Guarded where
  normal := { writes := [1, 0], read := 0 }
  prefixWrites := [1]

def origin : List (Option String) := [some "a", some "b"]

def seen : List (Option String) := [some "c", some "c"]

def marked : List (Option String) := [some "temporary", some "persistent"]

def restored : List (Option String) := [some "a", some "persistent"]

theorem callback_sees_both_writes :
    commit origin guard.normal.writes (some "c") = seen := by
  decide

theorem body_marks_both :
    runBody .returned seen = (marked, .ok "returned") := by
  simp [runBody, seen, marked]

theorem raised_marks_both :
    runBody .raised seen = (marked, .error "consumer") := by
  simp [runBody, seen, marked]

theorem argument_unused (exit : Exit) (items : List (Option String)) (argument : Option String) :
    (consumer exit items argument ()).1 = (runBody exit items).1 := by
  rfl

theorem returning_cleanup :
    cleanupRun guard 0 origin (some "c") (consumer .returned) () (fun _ => false) =
      ((), (restored, .completed (.ok "returned"))) := by
  simp [cleanupRun, pendingConsumer, guardedRun, trace, deliver, finish, commit,
    guard, origin, consumer, runBody, restored]

theorem raised_cleanup :
    cleanupRun guard 0 origin (some "c") (consumer .raised) () (fun _ => false) =
      ((), (restored, .completed (.error (some "consumer")))) := by
  simp [cleanupRun, pendingConsumer, guardedRun, trace, deliver, finish, commit,
    guard, origin, consumer, runBody, restored]

theorem nil_skips (exit : Exit) :
    pendingConsumer guard origin none (consumer exit) () =
      (commit origin guard.prefixWrites none, (), .error none) := by
  rfl

theorem same_exit : judge .returned .returned = .shared := by
  decide

theorem raised_is_not_returned : judge .raised .returned = .different := by
  decide

end Rbs.CallbackBody
