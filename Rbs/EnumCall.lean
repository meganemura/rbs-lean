import Rbs.EnumWrite
import Rbs.ReaderGuard

/-!
Can any intermediate contract cover every modeled return of a writer
and fit the consumer at a call? The call uses the same successful read
as its guard. The guard may skip an invocation, including its effects.
-/
namespace Rbs.EnumCall
open Rbs.Reader Rbs.EnumWrite

inductive Policy where
  | direct
  | ifCapturedTruthy

def forwards : Policy → Return → Bool
  | .direct, _ => true
  | .ifCapturedTruthy, v => truthy v

/-- For the guarded decision, nil represents a skipped call. The
    consumer's declared parameter type itself remains unchanged. -/
def permitted : Policy → Domain → Domain
  | .direct, p => p
  | .ifCapturedTruthy, p => { p with nullable := true }

theorem permitted_iff (policy : Policy) (p : Domain) (v : Return) :
    Reader.Accepts (permitted policy p) v ↔
      (forwards policy v = true → Reader.Accepts p v) := by
  cases policy <;> cases v <;> simp [permitted, forwards, truthy, Reader.Accepts]

def Via (labels : List String) (writer : Writer) (policy : Policy)
    (parameter : Domain) (candidate : Return → Prop) : Prop :=
  (∀ s, Admits writer s → candidate (decode labels s)) ∧
    (∀ v, candidate v → forwards policy v = true → Reader.Accepts parameter v)

theorem possible_iff (labels : List String) (w : Writer) (policy : Policy) (p : Domain) :
    witness labels w (permitted policy p) = none ↔
      ∃ candidate, Via labels w policy p candidate := by
  rw [witness_none_iff]
  constructor
  · exact fun h => ⟨Reader.Accepts (permitted policy p), h,
      fun v hv => (permitted_iff _ _ v).mp hv⟩
  · rintro ⟨_, supplies, fits⟩ s hs
    exact (permitted_iff _ _ _).mpr (fits _ (supplies s hs))

/-- A successful check at each edge is sufficient for the direct call. -/
theorem compose {labels : List String} {w : Writer} {reader parameter : Domain}
    (producer : witness labels w reader = none)
    (consumer : Rbs.checkSpec reader.field parameter.field = true) :
    witness labels w parameter = none :=
  (witness_none_iff _ _ _).mpr fun s hs =>
    (inclusion_iff _ _).mp consumer _ ((witness_none_iff _ _ _).mp producer s hs)

/-- The failed transition really reaches the parameter under this policy. -/
theorem blocked {labels : List String} {w : Writer} {policy : Policy}
    {p : Domain} {s : String} (h : witness labels w (permitted policy p) = some s) :
    Admits w s ∧ forwards policy (decode labels s) = true ∧
      ¬ Reader.Accepts p (decode labels s) ∧ ¬ ∃ candidate, Via labels w policy p candidate := by
  obtain ⟨input, reject⟩ := witness_valid h
  rw [permitted_iff] at reject
  have forward : forwards policy (decode labels s) = true := by
    apply Decidable.byContradiction
    intro skipped
    exact reject (fun h => False.elim (skipped h))
  exact ⟨input, forward, fun hv => reject (fun _ => hv),
    by rw [← possible_iff, h]; simp⟩

end Rbs.EnumCall
