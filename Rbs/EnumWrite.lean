import Rbs.Reader

/-!
One selected attribute, explicit string input and successful storage of
that exact string. The assumed decoder maps known labels to themselves
and all other stored strings to nil. This is a conditional model of the
transition. Database acceptance and Rails serialization are unproved.
-/
namespace Rbs.EnumWrite

inductive Writer where
  | literals (inputs : List String)
  | anyString

def Admits : Writer → String → Prop
  | .literals inputs, s => s ∈ inputs
  | .anyString, _ => True

def decode (labels : List String) (s : String) : Reader.Return :=
  if s ∈ labels then .scalar (.string s) else .nilValue

def Spec (labels : List String) (writer : Writer) (reader : Reader.Domain) : Prop :=
  ∀ s, Admits writer s → Reader.Accepts reader (decode labels s)

private def bound : List String → Nat
  | [] => 0
  | x :: xs => max (x.length + 1) (bound xs)

private theorem below {s : String} {labels : List String} (h : s ∈ labels) :
    s.length < bound labels := by
  induction labels with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

-- Prefer the concrete replay input. Handle an actual label named "unmapped".
def unknown (labels : List String) : String :=
  if "unmapped" ∈ labels then String.ofList (List.replicate (bound labels) 'x')
  else "unmapped"

theorem unknown_fresh (labels : List String) : unknown labels ∉ labels := by
  unfold unknown
  split
  · intro h
    have shorter := below h
    simp at shorter
  · assumption

def probes (labels : List String) : Writer → List String
  | .literals inputs => inputs
  | .anyString => unknown labels :: labels

theorem probes_iff (labels : List String) (w : Writer) (r : Reader.Domain) :
    (∀ s ∈ probes labels w, Reader.Accepts r (decode labels s)) ↔ Spec labels w r := by
  cases w with
  | literals => rfl
  | anyString =>
    refine ⟨?_, fun h s _ => h s trivial⟩
    intro h s _
    by_cases known : s ∈ labels
    · exact h s (List.mem_cons_of_mem _ known)
    · have probe := h (unknown labels) List.mem_cons_self
      simpa [decode, known, unknown_fresh] using probe

def witness (labels : List String) (w : Writer) (r : Reader.Domain) : Option String :=
  (probes labels w).find? fun s => decide (¬ Rbs.Accepts r.field (decode labels s).row)

theorem witness_none_iff (labels : List String) (w : Writer) (r : Reader.Domain) :
    witness labels w r = none ↔ Spec labels w r := by
  rw [← probes_iff]
  simp [witness, List.find?_eq_none, ← Reader.accepts_iff]

theorem witness_valid {labels : List String} {w : Writer} {r : Reader.Domain} {s : String}
    (h : witness labels w r = some s) :
    Admits w s ∧ ¬ Reader.Accepts r (decode labels s) := by
  unfold witness at h
  have probe := List.mem_of_find?_eq_some h
  have found := List.find?_some h
  refine ⟨?_, fun accepted => of_decide_eq_true found ((Reader.accepts_iff _ _).mpr accepted)⟩
  cases w with
  | literals => exact probe
  | anyString => trivial

/-- No finite label set makes a total string writer consistent with a
    reader that rules out nil, under the specified decoder. -/
theorem unrestricted_iff (labels : List String) (r : Reader.Domain) :
    Spec labels .anyString r ↔ r.nullable = true ∧
      ∀ s ∈ labels, Reader.Accepts r (.scalar (.string s)) := by
  rw [← probes_iff]
  simp only [probes, List.forall_mem_cons]
  simp only [decode, unknown_fresh, if_false]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun h => by rw [if_pos h])

end Rbs.EnumWrite
