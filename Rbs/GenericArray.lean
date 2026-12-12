import Rbs.Tuple

/-! Homogeneous arrays, including Ruby's nil padding for positive gaps. -/
namespace Rbs.GenericArray
open Reader (Domain Return)
open Tuple (Values miss miss_none miss_some sample sample_ok)

def Fits (a : Domain) (xs : Values) := ∀ x ∈ xs, Reader.Accepts a x

def Includes (a b : Domain) := ∀ xs, Fits a xs → Fits b xs

theorem read_iff (a b : Domain) : miss a b = none ↔ Includes a b := by
  rw [miss_none]
  constructor
  · exact fun h xs hx x mem => h x (hx x mem)
  · intro h x hx
    exact h [x] (by simpa [Fits]) x (by simp)

/-- An offset equal to the length appends. Larger offsets fill the gap. -/
def store : Values → Nat → Return → Values
  | [], n, v => List.replicate n .nilValue ++ [v]
  | _ :: tail, 0, v => v :: tail
  | x :: tail, n + 1, v => x :: store tail n v

theorem store_iff {a : Domain} {xs : Values} (h : Fits a xs) (n : Nat) (v : Return) :
    Fits a (store xs n v) ↔ Reader.Accepts a v ∧
      (xs.length < n → Reader.Accepts a .nilValue) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simp [store, Fits]
    | succ n =>
      simp [store, Fits, List.mem_replicate, or_imp, forall_and, and_comm]
  | cons x xs ih =>
    have hcons (ys : Values) (z : Return) :
        Fits a (z :: ys) ↔ Reader.Accepts a z ∧ Fits a ys := by
      simp [Fits, or_imp, forall_and]
    obtain ⟨hx, ht⟩ := (hcons xs x).mp h
    cases n with
    | zero => simp [store, hcons, ht]
    | succ n => simp [store, hcons, hx, ih ht]

inductive Access where
  | read
  | append
  | assign (index : Nat)

def offset (mode : Access) (xs : Values) : Nat :=
  match mode with
  | .assign i => i
  | _ => xs.length

def Spec (mode : Access) (a b : Domain) :=
  Includes a b ∧ (mode ≠ .read → ∀ xs, Fits a xs → ∀ v, Reader.Accepts b v →
    Fits a (store xs (offset mode xs) v))

inductive Issue where
  | read (v : Return)
  | write (v : Return)
  | gap (v : Return)

def witness (mode : Access) (a b : Domain) : Option Issue :=
  match miss a b with
  | some x => some (.read x)
  | none =>
    match mode with
    | .read => none
    | _ =>
      match miss b a with
      | some x => some (.write x)
      | none => if offset mode [] > 0 ∧ a.nullable = false then some (.gap (sample b)) else none

theorem witness_valid {mode : Access} {a b : Domain} {issue : Issue}
    (h : witness mode a b = some issue) :
    match issue with
    | .read x => Fits a [x] ∧ ¬ Fits b [x]
    | .write v | .gap v => Includes a b ∧ mode ≠ .read ∧ Fits a [] ∧ Fits b [] ∧
        Reader.Accepts b v ∧ ¬ Fits a (store [] (offset mode []) v) := by
  have empty : Fits a [] := by simp [Fits]
  unfold witness at h
  split at h
  · rename_i hm
    cases h
    simpa [Fits] using miss_some hm
  · rename_i hm
    have incl := (read_iff a b).mp hm
    split at h
    · contradiction
    · rename_i ne
      split at h
      · rename_i bad
        cases h
        exact ⟨incl, ne, empty, incl [] empty, (miss_some bad).1,
          fun ok => (miss_some bad).2 ((store_iff empty _ _).mp ok).1⟩
      · split at h
        · rename_i gap
          cases h
          refine ⟨incl, ne, empty, incl [] empty, sample_ok _, fun ok => ?_⟩
          have nilOk := ((store_iff empty _ _).mp ok).2 gap.1
          simp [Reader.Accepts, gap.2] at nilOk
        · contradiction

theorem witness_none_iff (mode : Access) (a b : Domain) :
    witness mode a b = none ↔ Spec mode a b := by
  constructor
  · intro clear
    cases ab : miss a b with
    | some x => simp [witness, ab] at clear
    | none =>
      refine ⟨(read_iff ..).mp ab, ?_⟩
      intro ne xs h v hv
      have conditions : miss b a = none ∧ (0 < offset mode [] → a.nullable = true) := by
        cases mode <;> cases ba : miss b a <;> simp_all [witness, offset]
      refine (store_iff h _ _).mpr ⟨(miss_none ..).mp conditions.1 v hv, ?_⟩
      intro gap
      apply conditions.2
      cases mode <;> simp [offset] at * <;> omega
  · intro spec
    cases e : witness mode a b with
    | none => rfl
    | some issue =>
      have bad := witness_valid e
      cases issue with
      | read x => exact False.elim (bad.2 (spec.1 _ bad.1))
      | write v | gap v =>
        obtain ⟨_, ne, ha, _, hv, fail⟩ := bad
        exact False.elim (fail (spec.2 ne _ ha _ hv))

end Rbs.GenericArray
