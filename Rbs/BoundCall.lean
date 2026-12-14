import Rbs.Reader

/-! Explicit application of a three-parameter method. The last
parameter is bounded by one of the first two slots or a constant
domain. Parameter roles are supplied by the signature projection. -/
namespace Rbs.BoundCall
open Reader

inductive Upper where
  | first
  | second
  | fixed (domain : Domain)

def instantiate (upper : Upper) (a p : Domain) : Domain :=
  match upper with
  | .first => a
  | .second => p
  | .fixed d => d

inductive Verdict where
  | tooFew
  | tooMany
  | mismatch
  | accepted
  deriving DecidableEq

def judge (upper : Upper) (args : List Domain) : Verdict :=
  match args with
  | [a, p, b] =>
    if Rbs.checkSpec b.field (instantiate upper a p).field then .accepted else .mismatch
  | _ :: _ :: _ :: _ :: _ => .tooMany
  | _ => .tooFew

theorem arity_iff (upper : Upper) (args : List Domain) :
    (judge upper args = .tooFew ↔ args.length < 3) ∧
    (judge upper args = .tooMany ↔ 3 < args.length) := by
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [judge]
  | [_, _, _] => simp [judge]; split <;> simp

/-- After binding the earlier parameters, each value of the final
argument type must be admitted by the instantiated upper bound. -/
theorem accepted_iff (upper : Upper) (args : List Domain) :
    judge upper args = .accepted ↔ ∃ a p b, args = [a, p, b] ∧
      ∀ v, Reader.Accepts b v → Reader.Accepts (instantiate upper a p) v := by
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [judge]
  | [_, _, _] => simp [judge, Reader.inclusion_iff, and_assoc]

-- Unfolding `instantiate` inside the `if` leaves its decidability instance
-- unreduced, which simp then rejects; this lemma removes the `if` first.
theorem accepted_three_iff (upper : Upper) (a p b : Domain) :
    judge upper [a, p, b] = .accepted ↔
      Rbs.checkSpec b.field (instantiate upper a p).field = true := by
  simp [judge]

/-- A change from the second to the first slot preserves the accepted
applications for every final argument type exactly when the two earlier
arguments denote the same domain. -/
theorem capture_iff (a p : Domain) :
    (∀ b, judge .first [a, p, b] = .accepted ↔ judge .second [a, p, b] = .accepted) ↔
      Reader.agreement a p = true := by
  simp only [accepted_three_iff]
  simp [Reader.inclusion_iff, instantiate, Reader.agreement_iff]
  constructor
  · intro h v
    exact ⟨(h a).mp (fun _ x => x) v, (h p).mpr (fun _ x => x) v⟩
  · intro h b
    exact ⟨fun ok v hv => (h v).mp (ok v hv), fun ok v hv => (h v).mpr (ok v hv)⟩

end Rbs.BoundCall
