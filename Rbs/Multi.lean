import Rbs

/-!
The adapter aligns two types with the same set of keys into a list of fields.
The meaning of a record is a conjunction of constraints on a single row.
-/
namespace Rbs.Multi

structure Field where
  key : String
  source : Record
  target : Record
  deriving DecidableEq

/-- Each key names a single pair of field types. -/
def WellFormed (fields : List Field) : Prop :=
  ∀ f ∈ fields, ∀ g ∈ fields, f.key = g.key → f = g

/-- Only observations at declared keys matter. -/
def Accepts (side : Field → Record) (fields : List Field) (row : String → Row) : Prop :=
  ∀ f ∈ fields, Rbs.Accepts (side f) (row f.key)

def Spec (fields : List Field) : Prop :=
  ∀ row, Accepts Field.source fields row → Accepts Field.target fields row

/-- Reordering the aligned fields leaves the substitution contract unchanged. -/
theorem spec_perm {xs ys : List Field} (perm : xs.Perm ys) : Spec xs ↔ Spec ys := by
  simp only [Spec, Accepts, perm.mem_iff]

structure Failure where
  field : Field
  reason : Reason

/-- Zero satisfies every other field, so a single counterexample extends to a whole row. -/
def Failure.witness (d : Failure) (key : String) : Row :=
  if key = d.field.key then d.reason.witness else .integer 0

def failures (fields : List Field) : List Failure :=
  fields.flatMap fun f => (Rbs.failures f.source f.target).map (Failure.mk f)

def checkSpec (fields : List Field) : Bool :=
  (failures fields).isEmpty

theorem failure_iff (fields : List Field) (d : Failure) :
    d ∈ failures fields ↔ d.field ∈ fields ∧
      d.reason ∈ Rbs.failures d.field.source d.field.target := by
  cases d
  simp [failures]

theorem failure_witness {fields : List Field} (wf : WellFormed fields)
    {d : Failure} (mem : d ∈ failures fields) :
    Accepts Field.source fields d.witness ∧ ¬ Accepts Field.target fields d.witness := by
  obtain ⟨hf, reason⟩ := (failure_iff fields d).mp mem
  obtain ⟨hs, ht⟩ := (Rbs.failure_iff _ _ _).mp reason
  constructor
  · intro g hg
    by_cases same : g.key = d.field.key
    · rw [wf g hg d.field hf same]
      simpa [Failure.witness] using hs
    · simp [Failure.witness, same, Rbs.Accepts]
  · intro accepted
    apply ht
    simpa [Failure.witness] using accepted d.field hf

theorem checkSpec_sound {fields : List Field} (ok : checkSpec fields = true) : Spec fields := by
  intro row before f hf
  have good : Rbs.checkSpec f.source f.target = true := by
    unfold Rbs.checkSpec
    cases eq : Rbs.failures f.source f.target with
    | nil => rfl
    | cons r rs =>
      have mem : Failure.mk f r ∈ failures fields :=
        (failure_iff _ _).mpr ⟨hf, by simp [eq]⟩
      simp [checkSpec] at ok
      simp [ok] at mem
  exact Rbs.checkSpec_sound good _ (before f hf)

theorem checkSpec_complete {fields : List Field} (wf : WellFormed fields) (h : Spec fields) :
    checkSpec fields = true := by
  unfold checkSpec
  cases eq : failures fields with
  | nil => rfl
  | cons d rest =>
    have mem : d ∈ failures fields := by simp [eq]
    obtain ⟨hs, ht⟩ := failure_witness wf mem
    exact (ht (h d.witness hs)).elim

theorem checkSpec_iff {fields : List Field} (wf : WellFormed fields) :
    checkSpec fields = true ↔ Spec fields :=
  ⟨checkSpec_sound, checkSpec_complete wf⟩

instance (fields : List Field) : Decidable (WellFormed fields) := by
  unfold WellFormed
  infer_instance

def validate (fields : List Field) : Bool :=
  decide (WellFormed fields)

theorem validate_iff (fields : List Field) :
    validate fields = true ↔ WellFormed fields := by
  simp [validate]

/-- A conflicting declaration is an input error, distinct from a rejected substitution. -/
def verdict (fields : List Field) : Option (List Failure) :=
  if validate fields then some (failures fields) else none

theorem verdict_spec (fields : List Field) :
    match verdict fields with
    | none => ¬ WellFormed fields
    | some [] => WellFormed fields ∧ Spec fields
    | some (first :: rest) => WellFormed fields ∧ ∀ d ∈ first :: rest,
        Accepts Field.source fields d.witness ∧ ¬ Accepts Field.target fields d.witness := by
  unfold verdict
  by_cases valid : validate fields = true
  · rw [if_pos valid]
    have wf := (validate_iff fields).mp valid
    cases eq : failures fields with
    | nil => exact ⟨wf, checkSpec_sound (by simp [checkSpec, eq])⟩
    | cons d ds => exact ⟨wf, fun _ mem => failure_witness wf (eq.symm ▸ mem)⟩
  · rw [if_neg valid]
    exact fun wf => valid ((validate_iff fields).mpr wf)

end Rbs.Multi
