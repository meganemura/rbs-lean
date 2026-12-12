/-!
A read-only record with a single key, :id. Absence and a present nil are
different observations. Every integer is admitted by every type in this model.
-/
namespace Rbs

structure Record where
  required : Bool
  nullable : Bool
  deriving DecidableEq

inductive Row where
  | missing
  | nilValue
  | integer (value : Int)

def Accepts (t : Record) : Row → Prop
  | .missing   => t.required = false
  | .nilValue  => t.nullable = true
  | .integer _ => True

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

inductive Reason where
  | missingKey
  | nilValue

def Reason.witness : Reason → Row
  | .missingKey => .missing
  | .nilValue   => .nilValue

private def fails (source target : Record) : Reason → Bool
  | .missingKey => !source.required && target.required
  | .nilValue   => source.nullable && !target.nullable

def failures (source target : Record) : List Reason :=
  [Reason.missingKey, .nilValue].filter (fails source target)

def checkSpec (source target : Record) : Bool :=
  (failures source target).isEmpty

/-- Each diagnostic gives a counterexample, and neither kind is missed. -/
theorem failure_iff (source target : Record) (reason : Reason) :
    reason ∈ failures source target ↔
      Accepts source reason.witness ∧ ¬ Accepts target reason.witness := by
  unfold failures
  rw [List.mem_filter]
  cases reason <;> simp [fails, Reason.witness, Accepts]

/-- A passing check preserves acceptance, including for arbitrary integers. -/
theorem checkSpec_sound {source target : Record} (h : checkSpec source target = true) :
    Spec source target := by
  have transfer (r : Reason) (hs : Accepts source r.witness) : Accepts target r.witness := by
    have absent : r ∉ failures source target := by
      simp [checkSpec] at h
      simp [h]
    rw [failure_iff] at absent
    have nn : ¬¬ Accepts target r.witness := fun ht => absent ⟨hs, ht⟩
    cases r <;> simpa [Reason.witness, Accepts] using nn
  intro row hs
  cases row with
  | missing   => exact transfer .missingKey hs
  | nilValue  => exact transfer .nilValue hs
  | integer _ => trivial

/-- A valid substitution generates no diagnostics. -/
theorem checkSpec_complete {source target : Record} (h : Spec source target) :
    checkSpec source target = true := by
  unfold checkSpec
  cases eq : failures source target with
  | nil => rfl
  | cons reason rest =>
    have mem : reason ∈ failures source target := by simp [eq]
    obtain ⟨hs, ht⟩ := (failure_iff source target reason).mp mem
    exact (ht (h reason.witness hs)).elim

theorem checkSpec_iff (source target : Record) :
    checkSpec source target = true ↔ Spec source target :=
  ⟨checkSpec_sound, checkSpec_complete⟩

end Rbs
