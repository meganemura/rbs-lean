import Rbs.Intersection
import Rbs.Reader

/-!
Substitution of unary, successful call contracts. For an argument
matching more than one clause, compare the union of matching result
types or the first matching result type. The argument is a concrete
value. Neither policy models general inference or runtime dispatch.
-/
namespace Rbs.Method
open Reader

structure Overload where
  argument : Domain
  result : Domain

abbrev Contract := List Overload

def Calls (m : Contract) (x : Return) : Prop :=
  ∃ c ∈ m, Reader.Accepts c.argument x

def Yields (m : Contract) (x y : Return) : Prop :=
  ∃ c ∈ m, Reader.Accepts c.argument x ∧ Reader.Accepts c.result y

/-- The replacement must cover every required argument and refine
    results for that same argument. Extra arguments are harmless. -/
def Spec (replacement required : Contract) : Prop :=
  ∀ x, Calls required x →
    Calls replacement x ∧ (∀ y, Yields replacement x y → Yields required x y)

theorem trans {a b c : Contract} (ab : Spec a b) (bc : Spec b c) : Spec a c := by
  intro x hc
  obtain ⟨hb, returns⟩ := bc x hc
  obtain ⟨ha, returns'⟩ := ab x hb
  exact ⟨ha, fun y hy => returns y (returns' y hy)⟩

/-- For one signature this reduces to argument contravariance and
    result covariance. Every modeled argument domain has a value. -/
theorem singleton_iff (a b : Overload) :
    Spec [a] [b] ↔ Rbs.checkSpec b.argument.field a.argument.field = true ∧
      Rbs.checkSpec a.result.field b.result.field = true := by
  rw [inclusion_iff, inclusion_iff]
  simp only [Spec, Calls, Yields, List.mem_singleton, exists_eq_left]
  constructor
  · intro h
    let v := Return.scalar (ScalarExpr.sample b.argument.scalar)
    have hv : Reader.Accepts b.argument v := ScalarExpr.sample_accepts _
    exact ⟨fun x hx => (h x hx).1, fun y hy => ((h v hv).2 y ⟨(h v hv).1, hy⟩).2⟩
  · exact fun ⟨arg, res⟩ x hx => ⟨arg x hx, fun y hy => ⟨hx, res y hy.2⟩⟩

/-- The relational policy is insensitive to clause order. -/
theorem of_perm {a b : Contract} (order : a.Perm b) : Spec a b := by
  rintro x ⟨c, hc, hx⟩
  refine ⟨⟨c, order.mem_iff.mpr hc, hx⟩, ?_⟩
  rintro y ⟨d, hd, arg, result⟩
  exact ⟨d, order.mem_iff.mp hd, arg, result⟩

/-- A new clause can add only previously allowed results on inputs that
    were already supported. A singleton clause probes one specific pair. -/
theorem adjoin_iff (c : Overload) (m : Contract) :
    Spec (c :: m) m ↔
      ∀ x y, Calls m x → Reader.Accepts c.argument x → Reader.Accepts c.result y → Yields m x y := by
  constructor
  · exact fun h x y call arg result => (h x call).2 y ⟨c, List.mem_cons_self, arg, result⟩
  · intro h x hx
    obtain ⟨d, hd, arg⟩ := hx
    refine ⟨⟨d, List.mem_cons_of_mem _ hd, arg⟩, ?_⟩
    rintro y ⟨e, he, ax, ry⟩
    rcases List.mem_cons.mp he with rfl | hm
    · exact h x y ⟨d, hd, arg⟩ ax ry
    · exact ⟨e, hm, ax, ry⟩

def literal (v : ScalarExpr.Value) : Domain := ⟨false, .literal v⟩

private theorem literal_iff (v : ScalarExpr.Value) (z : Return) :
    Reader.Accepts (literal v) z ↔ z = .scalar v := by
  cases z <;> simp [literal, Reader.Accepts, ScalarExpr.Accepts]

theorem pair_iff (m : Contract) (x y : ScalarExpr.Value) (covered : Calls m (.scalar x)) :
    Spec (⟨literal x, literal y⟩ :: m) m ↔ Yields m (.scalar x) (.scalar y) := by
  rw [adjoin_iff]
  simp only [literal_iff]
  constructor
  · exact fun h => h _ _ covered rfl rfl
  · rintro h _ _ _ rfl rfl
    exact h

local instance (d : Domain) (x : Return) : Decidable (Reader.Accepts d x) :=
  decidable_of_iff _ (Reader.accepts_iff _ _)

instance (m : Contract) (x : Return) : Decidable (Calls m x) := by
  unfold Calls
  infer_instance

instance (m : Contract) (x y : Return) : Decidable (Yields m x y) := by
  unfold Yields
  infer_instance

private def literals (m : Contract) (field : Overload → Domain) :=
  m.flatMap fun c => Intersection.literals (.atom (field c).scalar)

def probes (m : Contract) (field : Overload → Domain) : List Return :=
  .nilValue :: (Intersection.representatives (literals m field)).map Return.scalar

private def Same (m : Contract) (field : Overload → Domain) (x x' : Return) : Prop :=
  ∀ c ∈ m, Reader.Accepts (field c) x ↔ Reader.Accepts (field c) x'

private theorem represented (a b : Contract) (field : Overload → Domain) (x : Return) :
    ∃ x' ∈ probes (a ++ b) field, Same a field x x' ∧ Same b field x x' := by
  cases x with
  | nilValue =>
    exact ⟨.nilValue, List.mem_cons_self, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | scalar v =>
    obtain ⟨w, mem, kind, same⟩ := Intersection.representative (literals (a ++ b) field) v
    refine ⟨.scalar w, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, mem, rfl⟩), ?_⟩
    apply List.forall_mem_append.mp
    intro c hc
    exact Intersection.accepts_congr (.atom (field c).scalar) v w kind
      (fun u hu => same u (List.mem_flatMap.mpr ⟨c, hc, hu⟩))

private theorem calls_congr {m : Contract} {x x' : Return} (same : Same m Overload.argument x x') :
    Calls m x ↔ Calls m x' :=
  exists_congr fun c => and_congr_right fun hc => same c hc

private theorem yields_congr {m : Contract} {x x' y y' : Return}
    (input : Same m Overload.argument x x') (output : Same m Overload.result y y') :
    Yields m x y ↔ Yields m x' y' :=
  exists_congr fun c => and_congr_right fun hc => and_congr (input c hc) (output c hc)

inductive Failure where
  | argument (x : Return)
  | result (x y : Return)

inductive Policy where
  | union
  | first

def selected (m : Contract) (x : Return) : Option Overload :=
  m.find? fun c => decide (Reader.Accepts c.argument x)

def First (m : Contract) (x y : Return) : Prop :=
  match selected m x with
  | none => False
  | some c => Reader.Accepts c.result y

instance (m : Contract) (x y : Return) : Decidable (First m x y) := by
  unfold First
  cases selected m x <;> dsimp <;> infer_instance

theorem first_refines_union {m : Contract} {x y : Return} (h : First m x y) :
    Yields m x y := by
  unfold First at h
  cases sel : selected m x with
  | none => simp [sel] at h
  | some c =>
    have found := List.find?_some sel
    exact ⟨c, List.mem_of_find?_eq_some sel, of_decide_eq_true found, by simpa [sel] using h⟩

private theorem selected_congr {m : Contract} {x x' : Return}
    (input : Same m Overload.argument x x') : selected m x = selected m x' := by
  induction m with
  | nil => rfl
  | cons c cs ih =>
    have head := input c List.mem_cons_self
    have tail := ih (fun d hd => input d (List.mem_cons_of_mem _ hd))
    unfold selected at *
    simp [List.find?_cons, head, tail]

namespace Policy

def Outputs : Policy → Contract → Return → Return → Prop
  | .union => Yields
  | .first => First

instance (p : Policy) (m : Contract) (x y : Return) : Decidable (p.Outputs m x y) := by
  cases p <;> unfold Outputs <;> infer_instance

def Spec (s t : Policy) (a b : Contract) : Prop :=
  ∀ x, Calls b x → Calls a x ∧ (∀ y, s.Outputs a x y → t.Outputs b x y)

private theorem outputs_congr (p : Policy) {m : Contract} {x x' y y' : Return}
    (input : Same m Overload.argument x x') (output : Same m Overload.result y y') :
    p.Outputs m x y ↔ p.Outputs m x' y' := by
  cases p with
  | union => exact yields_congr input output
  | first =>
    simp only [Outputs, First, selected_congr input]
    cases sel : selected m x' with
    | none => exact Iff.rfl
    | some c => exact output c (List.mem_of_find?_eq_some sel)

variable (s t : Policy)

theorem probes_iff (a b : Contract) :
    (∀ x ∈ probes (a ++ b) Overload.argument, Calls b x →
      Calls a x ∧ ∀ y ∈ probes (a ++ b) Overload.result, s.Outputs a x y → t.Outputs b x y) ↔ Spec s t a b := by
  constructor
  · intro h x hx
    obtain ⟨x', mem, xa, xb⟩ := represented a b Overload.argument x
    obtain ⟨accept, refineResult⟩ := h x' mem ((calls_congr xb).mp hx)
    refine ⟨(calls_congr xa).mpr accept, ?_⟩
    intro y hy
    obtain ⟨y', ymem, ya, yb⟩ := represented a b Overload.result y
    exact (outputs_congr t xb yb).mpr (refineResult y' ymem ((outputs_congr s xa ya).mp hy))
  · intro h x _ hx
    exact ⟨(h x hx).1, fun y _ => (h x hx).2 y⟩

def Violates (a b : Contract) : Failure → Prop
  | .argument x => Calls b x ∧ ¬ Calls a x
  | .result x y => Calls b x ∧ s.Outputs a x y ∧ ¬ t.Outputs b x y

private def checkAt (a b : Contract) (ys : List Return) (x : Return) : Option Failure :=
  if Calls b x then
    if Calls a x then
      (ys.find? fun y => decide (s.Outputs a x y ∧ ¬ t.Outputs b x y)).map (.result x)
    else some (.argument x)
  else none

def witness (a b : Contract) : Option Failure :=
  let ys := probes (a ++ b) Overload.result
  (probes (a ++ b) Overload.argument).findSome? (checkAt s t a b ys)

theorem witness_none_iff (a b : Contract) : witness s t a b = none ↔ Spec s t a b := by
  rw [← probes_iff, witness, List.findSome?_eq_none_iff]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases target : Calls b x
  · by_cases source : Calls a x <;>
      simp [checkAt, target, source, List.find?_eq_none]
  · simp [checkAt, target]

theorem witness_valid {a b : Contract} {failure : Failure} (h : witness s t a b = some failure) :
    Violates s t a b failure := by
  obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some h
  unfold checkAt at hx
  split at hx
  · rename_i required
    split at hx
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      have found := List.find?_some hy
      exact ⟨required, of_decide_eq_true found⟩
    · cases hx
      exact ⟨required, by assumption⟩
  · contradiction

end Policy

-- The original API and its theorems retain the union semantics.
abbrev witness := Policy.witness .union .union
abbrev Violates := Policy.Violates .union .union

theorem probes_iff (a b : Contract) :
    (∀ x ∈ probes (a ++ b) Overload.argument, Calls b x →
      Calls a x ∧ ∀ y ∈ probes (a ++ b) Overload.result, Yields a x y → Yields b x y) ↔ Spec a b :=
  Policy.probes_iff .union .union a b

theorem witness_none_iff (a b : Contract) : witness a b = none ↔ Spec a b :=
  Policy.witness_none_iff .union .union a b

theorem witness_valid {a b : Contract} {failure : Failure} (h : witness a b = some failure) :
    Violates a b failure :=
  Policy.witness_valid .union .union h

private theorem exists_selected {m : Contract} {x : Return} (h : Calls m x) :
    ∃ c, selected m x = some c := by
  cases sel : selected m x with
  | some c => exact ⟨c, rfl⟩
  | none =>
    obtain ⟨c, mem, accepted⟩ := h
    have skipped := List.find?_eq_none.mp sel c mem
    exact (skipped (decide_eq_true accepted)).elim

/-- If the implementation may produce any matching result, exactly
    when is every consumer accepting the first clause's results safe? -/
theorem trust_first_iff (m : Contract) :
    Policy.witness .union .first m m = none ↔
    ∀ x (p : Domain), (∀ y, First m x y → Reader.Accepts p y) →
      ∀ y, Yields m x y → Reader.Accepts p y := by
  rw [Policy.witness_none_iff]
  constructor
  · intro h x p accepts y produced
    have called : Calls m x := by
      obtain ⟨c, mem, input, _⟩ := produced
      exact ⟨c, mem, input⟩
    exact accepts y ((h x called).2 y produced)
  · intro safe x called
    obtain ⟨c, sel⟩ := exists_selected called
    refine ⟨called, ?_⟩
    simpa [Policy.Outputs, First, sel] using
      safe x c.result (by simp [First, sel])

/-- A failing comparison gives a consumer domain, namely the selected
    return type, and a permitted completed call rejected by that domain. -/
theorem trust_first_witness {m : Contract} {failure : Failure}
    (h : Policy.witness .union .first m m = some failure) :
    ∃ x y c, failure = .result x y ∧ selected m x = some c ∧
      Yields m x y ∧ ¬ Reader.Accepts c.result y := by
  have violation := Policy.witness_valid .union .first h
  cases failure with
  | argument x => exact (violation.2 violation.1).elim
  | result x y =>
    obtain ⟨called, produced, rejected⟩ := violation
    obtain ⟨c, sel⟩ := exists_selected called
    exact ⟨x, y, c, rfl, sel, produced, by simpa [Policy.Outputs, First, sel] using rejected⟩

end Rbs.Method
