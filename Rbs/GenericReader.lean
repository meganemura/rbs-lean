import Rbs.Origins

/-!
A direct subclass inherits a reader whose result is one formal
parameter of its parent. Actual arguments can be arbitrary types.
The edge and absence of an override come from the source adapter.
-/

namespace Rbs.GenericReader

structure Reader where
  owner : String
  params : List String
  result : String

def Layout (d : Reader) (args : List α) : Prop :=
  d.params.Nodup ∧ d.params.length = args.length ∧ d.result ∈ d.params

instance (d : Reader) (args : List α) : Decidable (Layout d args) := by
  unfold Layout
  infer_instance

/-- The result is the argument at the position declaring the variable. -/
def Spec (d : Reader) (parent : String) (args : List α) (i : Nat) (t : α) : Prop :=
  d.owner = parent ∧ d.params.Nodup ∧ d.params.length = args.length ∧
    d.params[i]? = some d.result ∧ args[i]? = some t

def instantiate (d : Reader) (parent : String) (args : List α) : Option (Nat × α) :=
  if d.owner = parent ∧ Layout d args then
    let j := d.params.idxOf d.result
    args[j]?.map fun t => (j, t)
  else none

private theorem index_iff {d : Reader} (unique : d.params.Nodup) (i : Nat) :
    d.params[i]? = some d.result ↔ d.result ∈ d.params ∧ d.params.idxOf d.result = i := by
  constructor
  · intro atIndex
    obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
    refine ⟨List.mem_of_getElem? atIndex, ?_⟩
    rw [← eq]
    exact Origins.index_eq d.params unique ⟨i, bound⟩
  · rintro ⟨mem, rfl⟩
    have witness := List.mem_iff_get.mp mem
    obtain ⟨k, hk⟩ := witness
    have pos : d.params.idxOf d.result = k.val := by
      rw [← hk]
      exact Origins.index_eq d.params unique k
    rw [pos]
    exact List.getElem?_eq_some_iff.mpr ⟨k.isLt, hk⟩

theorem instantiate_iff (d : Reader) (p : String) (args : List α) (i : Nat) (t : α) :
    instantiate d p args = some (i, t) ↔ Spec d p args i t := by
  unfold instantiate Spec
  by_cases h : d.params.Nodup
  · rw [index_iff h]
    simp [Layout, h, and_assoc, and_left_comm, and_comm]
    grind
  · simp [Layout, h]

theorem exists_iff (d : Reader) (p : String) (args : List α) :
    (∃ i t, instantiate d p args = some (i, t)) ↔ d.owner = p ∧ Layout d args := by
  constructor
  · rintro ⟨i, t, h⟩
    obtain ⟨owner, unique, len, atIndex, _⟩ := (instantiate_iff ..).mp h
    exact ⟨owner, unique, len, List.mem_of_getElem? atIndex⟩
  · rintro ⟨owner, unique, len, mem⟩
    have bound := List.idxOf_lt_length_iff.mpr mem
    have lt : d.params.idxOf d.result < args.length := len ▸ bound
    exact ⟨_, _, (instantiate_iff ..).mpr ⟨owner, unique, len, (index_iff unique _).mpr ⟨mem, rfl⟩,
      List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩⟩

/-- Applying an interpretation to the actual types before selection
agrees with interpreting the selected type afterwards. -/
theorem interpret (d : Reader) (p : String) (args : List α) (meaning : α → β) :
    instantiate d p (args.map meaning) =
      (instantiate d p args).map (fun pair => (pair.1, meaning pair.2)) := by
  have same : Layout d (args.map meaning) ↔ Layout d args := by simp [Layout]
  by_cases h : d.owner = p ∧ Layout d args
  · simp [instantiate, h, same, Option.map_map, Function.comp_def]
  · simp only [instantiate, same, h, ite_false, Option.map_none]

end Rbs.GenericReader
