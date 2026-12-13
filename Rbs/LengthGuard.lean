import Rbs.GenericArray

/-! The length a store needs is its index. A preceding guard that
provides that length makes the empty array unreachable there. -/
namespace Rbs.LengthGuard
open GenericArray

def needed (index : Nat) : Nat := index

inductive Verdict where
  | unreachable
  | reachable
  deriving DecidableEq, Repr

/-- `provided` is the minimum length a preceding guard establishes. -/
def judge (provided index : Nat) : Verdict :=
  if needed index ≤ provided then .unreachable else .reachable

theorem guard_covers_the_store : judge 1 1 = .unreachable := by
  decide

theorem empty_reaches_the_open_store : judge 0 1 = .reachable := by
  decide

theorem covered (provided index : Nat) (enough : index ≤ provided) :
    judge provided index = .unreachable := by
  simp only [judge, needed]
  split
  · rfl
  · next contra => exact absurd enough contra

theorem open_store (provided index : Nat) (short : provided < index) :
    judge provided index = .reachable := by
  simp only [judge, needed]
  split
  · next enough => exact absurd enough (Nat.not_le_of_gt short)
  · rfl

def integer : Reader.Domain := ⟨false, .integer⟩

@[simp] private theorem integer_miss :
    Tuple.miss ⟨false, .integer⟩ ⟨false, .integer⟩ = none := by
  cases h : Tuple.miss ⟨false, .integer⟩ ⟨false, .integer⟩ with
  | none => rfl
  | some _ =>
    exact absurd (Tuple.miss_some h).1 (Tuple.miss_some h).2

theorem guarded_integer_store :
    guardedStoreSafe 1 1 integer integer = true := by
  simp [guardedStoreSafe, integer, integer_miss]

theorem open_integer_store :
    guardedStoreSafe 0 1 integer integer = false := by
  simp [guardedStoreSafe, integer, integer_miss]

end Rbs.LengthGuard
