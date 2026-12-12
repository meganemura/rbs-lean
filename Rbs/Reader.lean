import Rbs

/-!
A saved fact, a generated reader signature and a consumer each describe
a set of possible return values. This checks decoded contracts only.
It assumes neither that recovery is accurate nor that a Ruby object obeys
its signature, and does not prove parsing, method resolution or execution.
-/
namespace Rbs.Reader

structure Domain where
  nullable : Bool
  scalar : ScalarExpr.Expr

/-- A reader returns a value, possibly nil. There is no missing key. -/
inductive Return where
  | nilValue
  | scalar (value : ScalarExpr.Value)

def Accepts (d : Domain) : Return → Prop
  | .nilValue => d.nullable = true
  | .scalar v => ScalarExpr.Accepts d.scalar v

def Spec (facts generated consumer : Domain) : Prop :=
  (∀ v, Accepts facts v ↔ Accepts generated v) ∧
  (∀ v, Accepts facts v → Accepts consumer v)

def Domain.field (d : Domain) : Record := ⟨true, d.nullable, d.scalar⟩

def Return.row : Return → Row
  | .nilValue => .nilValue
  | .scalar v => .present v

theorem accepts_iff (d : Domain) (v : Return) :
    Rbs.Accepts d.field v.row ↔ Accepts d v := by
  cases v with
  | nilValue => rfl
  | scalar v => exact accepts_present d.field v

private theorem represented {d : Domain} {r : Row} (h : Rbs.Accepts d.field r) :
    ∃ v : Return, v.row = r := by
  cases r with
  | missing => contradiction
  | nilValue => exact ⟨.nilValue, rfl⟩
  | integer n => exact ⟨.scalar (.integer n), rfl⟩
  | string s => exact ⟨.scalar (.string s), rfl⟩

theorem inclusion_iff (a b : Domain) :
    Rbs.checkSpec a.field b.field = true ↔ ∀ v, Accepts a v → Accepts b v := by
  rw [Rbs.checkSpec_iff]
  constructor
  · exact fun h v hv => (accepts_iff b v).mp (h _ ((accepts_iff a v).mpr hv))
  · intro h r hr
    obtain ⟨v, rfl⟩ := represented hr
    exact (accepts_iff b v).mpr (h v ((accepts_iff a v).mp hr))

def agreement (facts generated : Domain) : Bool :=
  Rbs.checkSpec facts.field generated.field && Rbs.checkSpec generated.field facts.field

def checkSpec (facts generated consumer : Domain) : Bool :=
  agreement facts generated && Rbs.checkSpec generated.field consumer.field

theorem agreement_iff (facts generated : Domain) :
    agreement facts generated = true ↔ ∀ v, Accepts facts v ↔ Accepts generated v := by
  rw [agreement, Bool.and_eq_true, inclusion_iff, inclusion_iff]
  exact ⟨fun ⟨fg, gf⟩ v => ⟨fg v, gf v⟩, fun h => ⟨fun v => (h v).mp, fun v => (h v).mpr⟩⟩

/-- The three single-field decisions check the agreement of both artifacts
    and every recovered return against the consumer's declared input. -/
theorem checkSpec_iff (facts generated consumer : Domain) :
    checkSpec facts generated consumer = true ↔ Spec facts generated consumer := by
  rw [checkSpec, Bool.and_eq_true, agreement_iff, inclusion_iff]
  exact ⟨fun ⟨eq, h⟩ => ⟨eq, fun v hv => h v ((eq v).mp hv)⟩,
         fun ⟨eq, h⟩ => ⟨eq, fun v hv => h v ((eq v).mpr hv)⟩⟩

/-- After agreement, any failed consumer check exhibits a return in both
    artifacts. The row rendered by the existing checker encodes that value. -/
theorem consumer_witness {facts generated consumer : Domain}
    (eq : agreement facts generated = true) {reason : Reason}
    (mem : reason ∈ failures generated.field consumer.field) :
    ∃ v : Return, v.row = reason.witness generated.field consumer.field ∧
      Accepts facts v ∧ Accepts generated v ∧ ¬ Accepts consumer v := by
  have ⟨hg, hc⟩ := (failure_iff _ _ _).mp mem
  obtain ⟨v, repr⟩ := represented hg
  rw [← repr, accepts_iff] at hg hc
  exact ⟨v, repr, ((agreement_iff _ _).mp eq v).mpr hg, hg, hc⟩

theorem rejected_consumer {facts generated consumer : Domain}
    (eq : agreement facts generated = true) (reject : checkSpec facts generated consumer = false) :
    ∃ reason : Reason, (failures generated.field consumer.field).head? = some reason ∧
      ∃ v : Return, v.row = reason.witness generated.field consumer.field ∧
        Accepts facts v ∧ Accepts generated v ∧ ¬ Accepts consumer v := by
  cases h : failures generated.field consumer.field with
  | nil => simp [checkSpec, eq, Rbs.checkSpec, h] at reject
  | cons reason rest =>
    exact ⟨reason, rfl, consumer_witness eq (by simp [h])⟩

/-- The three contracts tested independently on a concrete observation. -/
inductive Contract where
  | facts
  | generated
  | parameter
  deriving DecidableEq

def Contract.domain (f g p : Domain) : Contract → Domain
  | .facts => f
  | .generated => g
  | .parameter => p

/-- Reuse the membership decision of the single-field model. A nil
    observation is an actual row, never the absence of an observation. -/
def rejections (f g p : Domain) (v : Return) : List Contract :=
  [Contract.facts, .generated, .parameter].filter fun k =>
    !decide (Rbs.Accepts (Contract.domain f g p k).field v.row)

theorem rejection_iff (f g p : Domain) (v : Return) (k : Contract) :
    k ∈ rejections f g p v ↔ ¬ Accepts (Contract.domain f g p k) v := by
  have all : k ∈ [Contract.facts, .generated, .parameter] := by cases k <;> simp
  simp only [rejections, List.mem_filter, all, true_and, Bool.not_eq_true',
    decide_eq_false_iff_not, accepts_iff]

theorem rejections_empty_iff (f g p : Domain) (v : Return) :
    rejections f g p v = [] ↔ ∀ k, Accepts (Contract.domain f g p k) v := by
  constructor
  · intro h k
    have noFailure : k ∉ rejections f g p v := by simp [h]
    rw [rejection_iff, ← accepts_iff] at noFailure
    exact (accepts_iff _ _).mp (Decidable.byContradiction noFailure)
  · intro h
    cases hs : rejections f g p v with
    | nil => rfl
    | cons k ks => exact False.elim ((rejection_iff _ _ _ _ k).mp (by simp [hs]) (h k))

/-- When the contracts pass the static check, a concrete rejection is
    possible precisely when the value is outside the recovered domain.
    No assumption here says that Rails stays within this domain. -/
theorem compatible_observation_iff {f g p : Domain} (compatible : checkSpec f g p = true)
    (v : Return) : rejections f g p v = [] ↔ Accepts f v := by
  have spec := (checkSpec_iff _ _ _).mp compatible
  rw [rejections_empty_iff]
  constructor
  · exact fun h => h .facts
  · intro hv k
    cases k with
    | facts => exact hv
    | generated => exact (spec.1 v).mp hv
    | parameter => exact spec.2 v hv

end Rbs.Reader
