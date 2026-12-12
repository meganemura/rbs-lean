import Rbs.ScalarExpr

/-!
A read-only record with a single key, :id. Absence and a present nil are
different observations. The scalar type applies whenever a non-nil value is present.
-/
namespace Rbs

structure Record where
  required : Bool
  nullable : Bool
  scalar : ScalarExpr.Expr := .integer
  deriving DecidableEq

inductive Row where
  | missing
  | nilValue
  | integer (value : Int)
  | string (value : String)

def Accepts (t : Record) : Row → Prop
  | .missing   => t.required = false
  | .nilValue  => t.nullable = true
  | .integer n => ScalarExpr.Accepts t.scalar (.integer n)
  | .string s  => ScalarExpr.Accepts t.scalar (.string s)

instance (t : Record) (r : Row) : Decidable (Accepts t r) := by
  cases r <;> unfold Accepts <;> infer_instance

def Row.present : ScalarExpr.Value → Row
  | .integer n => .integer n
  | .string s => .string s

theorem accepts_present (t : Record) (v : ScalarExpr.Value) :
    Accepts t (.present v) ↔ ScalarExpr.Accepts t.scalar v := by
  cases v <;> rfl

def Record.sample (t : Record) : Row := .present (ScalarExpr.sample t.scalar)

theorem sample_accepts (s : Record) : Accepts s s.sample :=
  (accepts_present s _).mpr (ScalarExpr.sample_accepts _)

/-- Every row the caller may supply satisfies the callee's contract. -/
def Spec (source target : Record) : Prop :=
  ∀ row, Accepts source row → Accepts target row

/-- Even a nullable target that requires the key cannot receive an optional key. -/
theorem required_preserved {source target : Record} (h : Spec source target)
    (required : target.required = true) : source.required = true := by
  have missing := h .missing
  simp [Accepts, required] at missing
  exact missing

/-- The callee must allow a present nil whenever the caller can supply one. -/
theorem nullable_preserved {source target : Record} (h : Spec source target)
    (nullable : source.nullable = true) : target.nullable = true :=
  h .nilValue nullable

theorem scalar_preserved {source target : Record} (h : Spec source target) :
    ScalarExpr.Spec source.scalar target.scalar :=
  fun v hv => (accepts_present target v).mp (h _ ((accepts_present source v).mpr hv))

inductive Reason where
  | missingKey
  | nilValue
  | scalarType

def Reason.witness (r : Reason) (source target : Record) : Row :=
  match r with
  | .missingKey => .missing
  | .nilValue   => .nilValue
  | .scalarType => .present (ScalarExpr.probe source.scalar target.scalar)

private def fails (source target : Record) : Reason → Bool
  | .missingKey => !source.required && target.required
  | .nilValue   => source.nullable && !target.nullable
  | .scalarType => !ScalarExpr.checkSpec source.scalar target.scalar

def failures (source target : Record) : List Reason :=
  [Reason.missingKey, .nilValue, .scalarType].filter (fails source target)

def checkSpec (source target : Record) : Bool :=
  (failures source target).isEmpty

/-- Each diagnostic gives a counterexample, and no kind is missed. -/
theorem failure_iff (source target : Record) (reason : Reason) :
    reason ∈ failures source target ↔
      Accepts source (reason.witness source target) ∧ ¬ Accepts target (reason.witness source target) := by
  unfold failures
  rw [List.mem_filter]
  cases reason with
  | missingKey | nilValue => simp [fails, Reason.witness, Accepts]
  | scalarType =>
    obtain ⟨hs, ht⟩ := ScalarExpr.probe_iff source.scalar target.scalar
    simp [fails, Reason.witness, accepts_present, hs, ht, ← ScalarExpr.checkSpec_iff]

/-- A passing check preserves acceptance, including for arbitrary scalar values. -/
theorem checkSpec_sound {source target : Record} (h : checkSpec source target = true) :
    Spec source target := by
  have transfer (r : Reason) (hs : Accepts source (r.witness source target)) : Accepts target (r.witness source target) := by
    have absent : r ∉ failures source target := by
      simp [checkSpec] at h
      simp [h]
    rw [failure_iff] at absent
    have nn : ¬¬ Accepts target (r.witness source target) := fun ht => absent ⟨hs, ht⟩
    exact Decidable.byContradiction nn
  obtain ⟨hs, ht⟩ := ScalarExpr.probe_iff source.scalar target.scalar
  have scalar := ht.mp ((accepts_present target _).mp
    (transfer .scalarType ((accepts_present source _).mpr hs)))
  intro row hs
  cases row with
  | missing   => exact transfer .missingKey hs
  | nilValue  => exact transfer .nilValue hs
  | integer n => exact scalar (.integer n) hs
  | string s => exact scalar (.string s) hs

/-- A valid substitution generates no diagnostics. -/
theorem checkSpec_complete {source target : Record} (h : Spec source target) :
    checkSpec source target = true := by
  unfold checkSpec
  cases eq : failures source target with
  | nil => rfl
  | cons reason rest =>
    have mem : reason ∈ failures source target := by simp [eq]
    obtain ⟨hs, ht⟩ := (failure_iff source target reason).mp mem
    exact (ht (h (reason.witness source target) hs)).elim

theorem checkSpec_iff (source target : Record) :
    checkSpec source target = true ↔ Spec source target :=
  ⟨checkSpec_sound, checkSpec_complete⟩

/-- On base types, the new decision is exactly the original three conditions. -/
theorem base_iff (sr sn tr tn : Bool) (s t : Scalar) :
    checkSpec ⟨sr, sn, s⟩ ⟨tr, tn, t⟩ = true ↔
      (tr = true → sr = true) ∧ (sn = true → tn = true) ∧ s = t := by
  cases s <;> cases t <;> cases sr <;> cases sn <;> cases tr <;> cases tn <;> decide

end Rbs
