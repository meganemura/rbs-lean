import Rbs.StaticCall

/-!
The method contract stays fixed. Only the supplied expression type
changes. This is a check of static consumer requirements, independent
of evaluation order, actual returns, or the safety of a Ruby rewrite.
-/
namespace Rbs.StaticEdit

open Method (Contract Overload)
open Reader (Domain Return)
open StaticCall (Selects choose choose_iff check Verdict)

def Fits (m : Contract) (arg p : Domain) : Prop :=
  ∃ c i, Selects m arg c i ∧ ∀ v, Reader.Accepts c.result v → Reader.Accepts p v

/-- At least one consumer must be valid originally. This prevents
    vacuous success on an unresolved original call. -/
def Preserves (m : Contract) (before after : Domain) : Prop :=
  (∃ p, Fits m before p) ∧ ∀ p, Fits m before p → Fits m after p

/-- The previous selected result is the strongest original requirement.
    Keep the old index and the new decision, or report no baseline. -/
def compare (m : Contract) (before after : Domain) : Option (Nat × Verdict) :=
  match choose m before with
  | none => none
  | some (c, i) => some (i, check m after c.result)

theorem fits_iff (m : Contract) (arg p : Domain) :
    Fits m arg p ↔ ∃ i, check m arg p = .accepted i := by
  simp only [Fits, StaticCall.accepted_iff]
  exact exists_comm

private theorem fits_selected {m : Contract} {arg : Domain} {c : Overload} {i : Nat}
    (sel : choose m arg = some (c, i)) : Fits m arg c.result :=
  ⟨c, i, (choose_iff _ _ _ _).mp sel, fun _ h => h⟩

theorem no_baseline_iff (m : Contract) (a b : Domain) :
    compare m a b = none ↔ ¬ ∃ p, Fits m a p := by
  unfold compare
  cases sel : choose m a with
  | none => simp [Fits, ← choose_iff, sel]
  | some pair =>
    rcases pair with ⟨c, i⟩
    exact iff_of_false (by simp) (fun h => h ⟨c.result, fits_selected sel⟩)

theorem preserves_iff (m : Contract) (a b : Domain) :
    (∃ i j, compare m a b = some (i, .accepted j)) ↔ Preserves m a b := by
  cases sel : choose m a with
  | none => simp [compare, sel, Preserves, Fits, ← choose_iff]
  | some pair =>
    rcases pair with ⟨c, i⟩
    have before := fits_selected sel
    constructor
    · rintro ⟨_, j, passed⟩
      have ok : check m b c.result = .accepted j := (by
        simp only [compare, sel, Option.some.injEq, Prod.mk.injEq] at passed
        exact passed.2)
      obtain ⟨d, chosen, narrows⟩ := (StaticCall.accepted_iff _ _ _ _).mp ok
      refine ⟨⟨_, before⟩, ?_⟩
      rintro p ⟨old, k, chosenOld, accepts⟩
      have same := (choose_iff _ _ _ _).mpr chosenOld
      rw [sel] at same
      cases same
      exact ⟨d, j, chosen, fun v hv => accepts v (narrows v hv)⟩
    · intro h
      obtain ⟨j, ok⟩ := (fits_iff _ _ _).mp (h.2 _ before)
      exact ⟨i, j, by simp [compare, sel, ok]⟩

theorem lost_iff (m : Contract) (a b : Domain) (i : Nat) :
    compare m a b = some (i, .noMatch) ↔
      (∃ c, Selects m a c i) ∧ choose m b = none := by
  simp only [compare, ← choose_iff, StaticCall.choose_none_iff]
  cases sel : choose m a with
  | none => simp
  | some pair => rcases pair with ⟨c, j⟩; simp [StaticCall.no_match_iff]

theorem rejected_witness {m : Contract} {a b : Domain} {i j : Nat} {row : Row}
    (h : compare m a b = some (i, .rejected j row)) :
    ∃ c d v, Selects m a c i ∧ Selects m b d j ∧ Return.row v = row ∧
      Reader.Accepts d.result v ∧ ¬ Reader.Accepts c.result v := by
  unfold compare at h
  split at h
  · contradiction
  · rename_i c k sel
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, failed⟩ := h
    obtain ⟨d, v, chosen, witness⟩ := StaticCall.rejected_witness failed
    exact ⟨c, d, v, (choose_iff _ _ _ _).mp sel, chosen, witness⟩

/-- A lost overload and a rejected result both distinguish a consumer
    that was valid before. No unresolved baseline can meet this premise. -/
theorem distinguishing_consumer {m : Contract} {a b : Domain} {i : Nat} {v : Verdict}
    (h : compare m a b = some (i, v)) (failed : ∀ j, v ≠ .accepted j) :
    ∃ p, Fits m a p ∧ ¬ Fits m b p := by
  unfold compare at h
  split at h
  · contradiction
  · rename_i c k sel
    have result := (Prod.mk.inj (Option.some.inj h)).2
    refine ⟨c.result, fits_selected sel, ?_⟩
    intro fits
    obtain ⟨j, accepted⟩ := (fits_iff _ _ _).mp fits
    exact failed j (result.symm.trans accepted)

end Rbs.StaticEdit
