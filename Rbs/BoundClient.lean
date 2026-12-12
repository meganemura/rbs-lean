import Rbs.BoundRecovery

/-! A provider optionally checks one argument and returns the second.
The client then checks that returned value. An operation has a fixed
success predicate per value. Outcomes record the first failed operation. -/
namespace Rbs.BoundClient
open Reader

inductive Provider where
  | first
  | second
  | direct

inductive Outcome where
  | firstFailed
  | secondFailed
  | consumerFailed
  | ok
  deriving DecidableEq

def run (provider : Provider) (p b : Bool) : Outcome :=
  if provider matches .first && !p then .firstFailed
  else if provider matches .second && !b then .secondFailed
  else if !b then .consumerFailed
  else .ok

def delivered : Outcome → Bool
  | .firstFailed | .secondFailed => false
  | .consumerFailed | .ok => true

/-- Forget the failing site, and keep the final value when available. -/
def result {α : Type} (outcome : Outcome) (value : α) : Option α :=
  match outcome with
  | .ok => some value
  | _ => none

theorem sites_iff (provider : Provider) (p b : Bool) :
    ((run provider p b = .firstFailed) ↔ provider = .first ∧ p = false) ∧
    ((run provider p b = .secondFailed) ↔ provider = .second ∧ b = false) ∧
    ((run provider p b = .consumerFailed) ↔
      b = false ∧ (provider = .direct ∨ (provider = .first ∧ p = true))) := by
  cases provider <;> cases p <;> cases b <;> simp [run]

theorem delivered_iff (provider : Provider) (p b : Bool) :
    delivered (run provider p b) = true ↔
    (provider = .first → p = true) ∧ (provider = .second → b = true) := by
  cases provider <;> cases p <;> cases b <;> simp [run, delivered]

theorem ok_iff (provider : Provider) (p b : Bool) :
    run provider p b = .ok ↔ (provider = .first → p = true) ∧ b = true := by
  cases provider <;> cases p <;> cases b <;> simp [run]

/-- Checking the second argument before returning preserves this coarse
observation for every value, even when it changes the exception site. -/
theorem same_result {α : Type} (p b : Bool) (value : α) :
    result (run .second p b) value = result (run .direct p b) value := by
  cases b <;> rfl

theorem relocate_iff (p b : Bool) :
    run .second p b = run .direct p b ↔ b = true := by
  cases p <;> cases b <;> simp [run]

/-- Either of the two original contracts suffices for all three
providers, assuming the operation succeeds exactly on the cap domain. -/
theorem valid_ok (u : BoundRecovery.Upper) (cap p b : Domain)
    (shape : u = .previous ∨ u = .fixed cap)
    (valid : BoundRecovery.Valid u cap p b)
    (op : Return → Bool) (spec : ∀ v, op v = true ↔ Reader.Accepts cap v)
    (x y : Return) (xp : Reader.Accepts p x) (yb : Reader.Accepts b y) (provider : Provider) :
    run provider (op x) (op y) = .ok := by
  rw [ok_iff, spec, spec]
  refine ⟨fun _ => valid.1 x xp, ?_⟩
  rcases shape with rfl | rfl
  · exact valid.1 y (valid.2 y yb)
  · exact valid.2 y yb

end Rbs.BoundClient
