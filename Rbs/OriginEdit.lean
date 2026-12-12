import Rbs.Origins

/-!
Compare two prefixes of local copies, ending at an ordered list of
reads. Both must resolve. A changed origin can be observed by giving
each parameter a distinct value, even if a shared input hides it.
-/

namespace Rbs.OriginEdit

open Origins

structure Program where
  copies : List Copy
  reads : List String

inductive Verdict (n : Nat) where
  | unbound
  | preserved (indices : List (Fin n))
  | changed (before after : List (Fin n))
  deriving DecidableEq

def check (ps : List String) (a b : Program) : Verdict ps.length :=
  match positions ps a.copies a.reads, positions ps b.copies b.reads with
  | some xs, some ys => if xs = ys then .preserved xs else .changed xs ys
  | _, _ => .unbound

def Preserves (ps : List String) (a b : Program) : Prop :=
  ∀ (α : Type) (args : Fin ps.length → α), ∃ values,
    execute ps a.copies a.reads args = some values ∧
    execute ps b.copies b.reads args = some values

theorem preserved_iff (ps : List String) (a b : Program) :
    (∃ xs, check ps a b = .preserved xs) ↔ Preserves ps a b := by
  have eq : (∃ xs, check ps a b = .preserved xs) ↔
      ∃ xs, positions ps a.copies a.reads = some xs ∧ positions ps b.copies b.reads = some xs := by
    unfold check
    cases positions ps a.copies a.reads <;> cases positions ps b.copies b.reads <;> simp
    split <;> grind
  rw [eq]
  constructor
  · rintro ⟨xs, ha, hb⟩ α args
    exact ⟨xs.map args, (positions_iff ..).mp ha α args, (positions_iff ..).mp hb α args⟩
  · exact fun h => h (Fin ps.length) id

theorem unbound_iff (ps : List String) (a b : Program) :
    check ps a b = .unbound ↔
      positions ps a.copies a.reads = none ∨ positions ps b.copies b.reads = none := by
  unfold check
  cases positions ps a.copies a.reads <;> cases positions ps b.copies b.reads <;> simp
  split <;> simp

/-- Distinct tags on the original parameters give concrete unequal results. -/
theorem changed_iff (ps : List String) (a b : Program) (xs ys : List (Fin ps.length)) :
    check ps a b = .changed xs ys ↔
      execute ps a.copies a.reads id = some xs ∧
      execute ps b.copies b.reads id = some ys ∧ xs ≠ ys := by
  change _ ↔ positions ps a.copies a.reads = some xs ∧
    positions ps b.copies b.reads = some ys ∧ xs ≠ ys
  unfold check
  cases positions ps a.copies a.reads <;> cases positions ps b.copies b.reads <;> simp
  split <;> grind

theorem shared_inputs {ps : List String} {a b : Program} {xs ys : List (Fin ps.length)}
    (h : check ps a b = .changed xs ys) (args : Fin ps.length → α) :
    execute ps a.copies a.reads args = execute ps b.copies b.reads args ↔
      xs.map args = ys.map args := by
  obtain ⟨ha, hb, _⟩ := (changed_iff ..).mp h
  rw [execute_map, execute_map, show positions ps a.copies a.reads = some xs from ha,
    show positions ps b.copies b.reads = some ys from hb]
  simp

end Rbs.OriginEdit
