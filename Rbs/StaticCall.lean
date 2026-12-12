import Rbs.Method

/-!
A static argument type is supplied explicitly. We neither infer it from
Ruby nor assume a refactoring preserves it. Select the first alternative
covering every value of that type, then check the consumer's parameter.
-/
namespace Rbs.StaticCall

open Method (Contract Overload)
open Reader (Domain Return)

/-- Every possible value of the expression fits this argument type. -/
def Covers (arg : Domain) (c : Overload) : Prop :=
  ∀ x, Reader.Accepts arg x → Reader.Accepts c.argument x

def Selects (m : Contract) (arg : Domain) (c : Overload) (idx : Nat) : Prop :=
  Covers arg c ∧ ∃ before after, m.zipIdx = before ++ (c, idx) :: after ∧
    ∀ earlier ∈ before, ¬ Covers arg earlier.1

def choose (m : Contract) (arg : Domain) : Option (Overload × Nat) :=
  m.zipIdx.find? fun z => Rbs.checkSpec arg.field z.1.argument.field

theorem choose_iff (m : Contract) (arg : Domain) (c : Overload) (idx : Nat) :
    choose m arg = some (c, idx) ↔ Selects m arg c idx := by
  simp only [choose, List.find?_eq_some_iff_append, Bool.not_eq_true', ← Bool.not_eq_true,
    Reader.inclusion_iff, Selects, Covers]

theorem selected_at {m : Contract} {arg : Domain} {c : Overload} {idx : Nat}
    (h : Selects m arg c idx) : m[idx]? = some c := by
  have found := (choose_iff _ _ _ _).mpr h
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨_, bound, eq⟩ := List.mem_zipIdx mem
  simp at bound eq
  simp [bound, eq]

private theorem forget_index (m : Contract) (arg : Domain) :
    (choose m arg).map Prod.fst = m.find? (fun c => Rbs.checkSpec arg.field c.argument.field) := by
  let test := fun c : Overload => Rbs.checkSpec arg.field c.argument.field
  change (m.zipIdx.find? (test ∘ Prod.fst)).map Prod.fst = m.find? test
  rw [← List.find?_map, List.zipIdx_map_fst]

theorem choose_none_iff (m : Contract) (arg : Domain) :
    choose m arg = none ↔ ∀ c ∈ m, ¬ Covers arg c := by
  have mapped : (choose m arg).map Prod.fst = none ↔ choose m arg = none := by simp
  rw [← mapped, forget_index, List.find?_eq_none]
  simp only [Reader.inclusion_iff, Covers]

/-- For a singleton input this reduces to exact-value selection. -/
theorem literal_selection (m : Contract) (x : ScalarExpr.Value) :
    (choose m (Method.literal x)).map Prod.fst = Method.selected m (.scalar x) := by
  rw [forget_index, Method.selected]
  congr 1
  funext c
  apply Bool.eq_iff_iff.mpr
  simp [Reader.inclusion_iff, Method.literal_iff]

inductive Verdict where
  | noMatch
  | accepted (idx : Nat)
  | rejected (idx : Nat) (row : Row)

def check (m : Contract) (arg consumer : Domain) : Verdict :=
  match choose m arg with
  | none => .noMatch
  | some (c, idx) =>
    match (failures c.result.field consumer.field).head? with
    | none => .accepted idx
    | some r => .rejected idx (r.witness c.result.field consumer.field)

theorem no_match_iff (m : Contract) (arg p : Domain) :
    check m arg p = .noMatch ↔ ∀ c ∈ m, ¬ Covers arg c := by
  rw [← choose_none_iff, check]
  split <;> simp_all
  split <;> simp

theorem accepted_iff (m : Contract) (arg p : Domain) (idx : Nat) :
    check m arg p = .accepted idx ↔
      ∃ c, Selects m arg c idx ∧ ∀ y, Reader.Accepts c.result y → Reader.Accepts p y := by
  simp only [← choose_iff, ← Reader.inclusion_iff, Rbs.checkSpec, check]
  cases h : choose m arg with
  | none => simp
  | some pair =>
    rcases pair with ⟨c, i⟩
    simp only [Option.some.injEq, Prod.mk.injEq, and_assoc, exists_eq_left']
    cases failures c.result.field p.field <;> simp

theorem rejected_witness {m : Contract} {arg p : Domain} {idx : Nat} {row : Row}
    (h : check m arg p = .rejected idx row) :
    ∃ c y, Selects m arg c idx ∧ Return.row y = row ∧
      Reader.Accepts c.result y ∧ ¬ Reader.Accepts p y := by
  unfold check at h
  split at h
  · contradiction
  · rename_i c i selected
    split at h
    · contradiction
    · rename_i reason failed
      cases h
      have eq : Reader.agreement c.result c.result = true :=
        (Reader.agreement_iff _ _).mpr (fun _ => Iff.rfl)
      have mem := List.mem_of_mem_head? (show reason ∈ (failures c.result.field p.field).head? from failed)
      obtain ⟨y, same, admitted, _, rejected⟩ := Reader.consumer_witness eq mem
      exact ⟨c, y, (choose_iff _ _ _ _).mp selected, same, admitted, rejected⟩

/-- Widening the supplied argument can lose a match but never selects
    an earlier clause. The result domain need not be preserved. -/
theorem widening_order {m : Contract} {a b : Domain} {c d : Overload} {i j : Nat}
    (widened : ∀ v, Reader.Accepts a v → Reader.Accepts b v)
    (narrow : choose m a = some (c, i)) (broad : choose m b = some (d, j)) :
    i ≤ j := by
  obtain ⟨_, k, hk, atK, earlier⟩ := List.find?_eq_some_iff_getElem.mp narrow
  obtain ⟨covers, l, hl, atL, _⟩ := List.find?_eq_some_iff_getElem.mp broad
  have ki : k = i := by simpa [List.getElem_zipIdx] using congrArg Prod.snd atK
  have lj : l = j := by simpa [List.getElem_zipIdx] using congrArg Prod.snd atL
  rw [← ki, ← lj]
  apply Nat.le_of_not_gt
  intro lt
  have skipped := earlier l lt
  rw [atL] at skipped
  have fits := (Reader.inclusion_iff _ _).mp covers
  have accepted := (Reader.inclusion_iff a d.argument).mpr (fun v h => fits v (widened v h))
  simp [accepted] at skipped

theorem no_match_widened {m : Contract} {a b : Domain}
    (widened : ∀ v, Reader.Accepts a v → Reader.Accepts b v)
    (noneAtA : choose m a = none) : choose m b = none :=
  (choose_none_iff _ _).mpr fun c mem covers =>
    (choose_none_iff _ _).mp noneAtA c mem (fun v h => covers v (widened v h))

end Rbs.StaticCall
