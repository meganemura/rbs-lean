/-!
A read-only record with a single key, :id. Absence and a present nil are
different observations. The scalar type applies whenever a non-nil value is present.
-/
namespace Rbs

inductive Scalar where
  | integer
  | string
  deriving DecidableEq

structure Record where
  required : Bool
  nullable : Bool
  scalar : Scalar := .integer
  deriving DecidableEq

inductive Row where
  | missing
  | nilValue
  | integer (value : Int)
  | string (value : String)

def Accepts (t : Record) : Row → Prop
  | .missing   => t.required = false
  | .nilValue  => t.nullable = true
  | .integer _ => t.scalar = .integer
  | .string _  => t.scalar = .string

instance (t : Record) (r : Row) : Decidable (Accepts t r) := by
  cases r <;> unfold Accepts <;> infer_instance

def Record.sample (t : Record) : Row :=
  match t.scalar with
  | .integer => .integer 0
  | .string => .string "s"

theorem sample_iff (s t : Record) : Accepts t s.sample ↔ t.scalar = s.scalar := by
  unfold Record.sample
  cases s.scalar <;> rfl

theorem sample_accepts (s : Record) : Accepts s s.sample :=
  (sample_iff s s).mpr rfl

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
    target.scalar = source.scalar :=
  (sample_iff source target).mp (h _ (sample_accepts source))

inductive Reason where
  | missingKey
  | nilValue
  | scalarType

def Reason.witness (r : Reason) (source : Record) : Row :=
  match r with
  | .missingKey => .missing
  | .nilValue   => .nilValue
  | .scalarType => source.sample

private def fails (source target : Record) : Reason → Bool
  | .missingKey => !source.required && target.required
  | .nilValue   => source.nullable && !target.nullable
  | .scalarType => decide (target.scalar ≠ source.scalar)

def failures (source target : Record) : List Reason :=
  [Reason.missingKey, .nilValue, .scalarType].filter (fails source target)

def checkSpec (source target : Record) : Bool :=
  (failures source target).isEmpty

/-- Each diagnostic gives a counterexample, and no kind is missed. -/
theorem failure_iff (source target : Record) (reason : Reason) :
    reason ∈ failures source target ↔
      Accepts source (reason.witness source) ∧ ¬ Accepts target (reason.witness source) := by
  unfold failures
  rw [List.mem_filter]
  cases reason <;> simp [fails, Reason.witness, sample_iff] <;> simp [Accepts]

/-- A passing check preserves acceptance, including for arbitrary scalar values. -/
theorem checkSpec_sound {source target : Record} (h : checkSpec source target = true) :
    Spec source target := by
  have transfer (r : Reason) (hs : Accepts source (r.witness source)) : Accepts target (r.witness source) := by
    have absent : r ∉ failures source target := by
      simp [checkSpec] at h
      simp [h]
    rw [failure_iff] at absent
    have nn : ¬¬ Accepts target (r.witness source) := fun ht => absent ⟨hs, ht⟩
    exact Decidable.byContradiction nn
  have same := (sample_iff source target).mp (transfer .scalarType (sample_accepts source))
  intro row hs
  cases row with
  | missing   => exact transfer .missingKey hs
  | nilValue  => exact transfer .nilValue hs
  | integer _ => exact same.trans hs
  | string _ => exact same.trans hs

/-- A valid substitution generates no diagnostics. -/
theorem checkSpec_complete {source target : Record} (h : Spec source target) :
    checkSpec source target = true := by
  unfold checkSpec
  cases eq : failures source target with
  | nil => rfl
  | cons reason rest =>
    have mem : reason ∈ failures source target := by simp [eq]
    obtain ⟨hs, ht⟩ := (failure_iff source target reason).mp mem
    exact (ht (h (reason.witness source) hs)).elim

theorem checkSpec_iff (source target : Record) :
    checkSpec source target = true ↔ Spec source target :=
  ⟨checkSpec_sound, checkSpec_complete⟩

end Rbs
