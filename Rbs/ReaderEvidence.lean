import Rbs.Reader

/-!
A candidate return contract must cover the saved read domain and
the supplied observations. This is a lower bound only. The generated
signature is checked separately, and no call reachability is assumed.
-/
namespace Rbs.Reader

def extendDomain (v : Return) (d : Domain) : Domain :=
  match v with
  | .nilValue => { d with nullable := true }
  | .scalar s => { d with scalar := .union d.scalar (.literal s) }

def lowerBound (facts : Domain) (values : List Return) : Domain :=
  values.foldr extendDomain facts

theorem lowerBound_iff (facts : Domain) (values : List Return) (v : Return) :
    Accepts (lowerBound facts values) v ↔ Accepts facts v ∨ v ∈ values := by
  induction values with
  | nil => simp [lowerBound]
  | cons a as ih =>
    have add : ∀ (x y : Return) (d : Domain),
        Accepts (extendDomain x d) y ↔ Accepts d y ∨ y = x := by
      intro x y d
      cases x <;> cases y <;> simp [extendDomain, Accepts, ScalarExpr.Accepts]
    change Accepts (extendDomain a (lowerBound facts as)) v ↔ _
    rw [add, ih, List.mem_cons, or_assoc, @or_comm (v ∈ as) _]

/-- A proposed contract can be any predicate over returns. -/
def Covers (facts : Domain) (values : List Return) (candidate : Return → Prop) : Prop :=
  (∀ v, Accepts facts v → candidate v) ∧ (∀ v ∈ values, candidate v)

theorem least_iff (f : Domain) (vs : List Return) (candidate : Return → Prop) :
    Covers f vs candidate ↔ ∀ v, Accepts (lowerBound f vs) v → candidate v := by
  simp only [lowerBound_iff]
  constructor
  · exact fun h v hv => hv.elim (h.1 v) (h.2 v)
  · exact fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩

def Fits (candidate : Return → Prop) (p : Domain) : Prop :=
  ∀ v, candidate v → Accepts p v

/-- This is the existing inclusion test and the parameter labels from
    the observation tests. Constructing a large literal union is unnecessary. -/
def possible (f g p : Domain) (vs : List Return) : Bool :=
  Rbs.checkSpec f.field p.field &&
    vs.all (fun v => !decide (Contract.parameter ∈ rejections f g p v))

theorem possible_iff (f g p : Domain) (vs : List Return) :
    possible f g p vs = true ↔ ∃ candidate, Covers f vs candidate ∧ Fits candidate p := by
  have observed (v : Return) :
      (!decide (Contract.parameter ∈ rejections f g p v)) = true ↔ Accepts p v := by
    rw [Bool.not_eq_true', decide_eq_false_iff_not, rejection_iff, Contract.domain, ← accepts_iff]
    exact Decidable.not_not
  simp only [possible, Bool.and_eq_true, inclusion_iff, List.all_eq_true, observed]
  constructor
  · intro h
    exact ⟨Accepts (lowerBound f vs), (least_iff _ _ _).mpr (fun _ hv => hv),
      (least_iff _ _ _).mp h⟩
  · rintro ⟨_, covered, fits⟩
    exact ⟨fun v hv => fits v (covered.1 v hv), fun v hv => fits v (covered.2 v hv)⟩

/-- Even discarding every saved fact cannot remove this blocker. -/
theorem observation_blocks {f g p : Domain} {v : Return}
    (rejected : Contract.parameter ∈ rejections f g p v)
    {candidate : Return → Prop} (included : candidate v) : ¬ Fits candidate p :=
  fun fits => (rejection_iff _ _ _ _ _).mp rejected (fits v included)

/-- A rejected saved value remains a blocker even when all samples pass. -/
theorem saved_blocks {f p : Domain} {vs : List Return} {candidate : Return → Prop}
    (rejected : Rbs.checkSpec f.field p.field = false) (covers : Covers f vs candidate) :
    ¬ Fits candidate p := by
  intro fits
  have ok := (inclusion_iff f p).mpr (fun v hv => fits v (covers.1 v hv))
  simp [rejected] at ok

end Rbs.Reader
