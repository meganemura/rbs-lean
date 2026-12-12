import Rbs.Origins

/-!
Direct keyword-to-field assignments and immediate reads on a fresh
object. The actual values have already been evaluated. The checker
separates binding, routing and the assumption about input contracts.
-/
namespace Rbs.KeywordReaders

structure Constructor where
  parameters : List String
  writes : List Origins.Copy
  readers : List String

def field (name : String) := "@" ++ name

def construct (c : Constructor) (keys : List String) (values : String → α) : Option (List α) :=
  Origins.run (fun k => if k ∈ keys then some (values k) else none) c.writes (c.readers.map field)

def sources (c : Constructor) : Option (List String) :=
  construct c c.parameters id

def Routed (c : Constructor) : Prop :=
  ∀ (keys : List String), c.parameters.Perm keys →
    ∀ (α : Type) (values : String → α), construct c keys values = some (c.readers.map values)

theorem reorder (c : Constructor) {keys : List String} (perm : c.parameters.Perm keys)
    (values : String → α) :
    construct c keys values = construct c c.parameters values := by
  simp only [construct, perm.mem_iff]

theorem execute_sources (c : Constructor) {keys : List String} (perm : c.parameters.Perm keys)
    (values : String → α) :
    construct c keys values = (sources c).map (List.map values) := by
  rw [reorder c perm]
  have eq : (fun k => if k ∈ c.parameters then some (values k) else none) =
      fun k => (if k ∈ c.parameters then some (id k) else none).map values := by
    funext k
    split <;> rfl
  unfold sources construct
  rw [eq, Origins.run_map]

theorem sources_iff (c : Constructor) :
    sources c = some c.readers ↔ Routed c := by
  constructor
  · intro h keys perm α values
    rw [execute_sources c perm, h]
    rfl
  · intro h
    simpa [sources] using h _ (.refl _) String id

/-- A failing routing check can always be replayed using distinct
keyword names as values, even when some runtime values coincide. -/
theorem counterexample (c : Constructor) {keys : List String} (perm : c.parameters.Perm keys)
    (h : sources c ≠ some c.readers) : construct c keys id ≠ some c.readers := by
  rw [reorder c perm]
  exact h

/-- Return conformance needs both a correctly routed value and a
successful input check. Input and result domains can differ. -/
theorem reader_type (c : Constructor) (ok : sources c = some c.readers)
    {keys : List String} (perm : c.parameters.Perm keys) (values : String → α)
    (input result : String → α → Prop)
    (admitted : ∀ k ∈ c.parameters, input k (values k))
    (declared : ∀ k ∈ c.readers, k ∈ c.parameters)
    (compatible : ∀ k ∈ c.readers, ∀ v, input k v → result k v)
    {i : Nat} {k : String} (atIndex : c.readers[i]? = some k) :
    ∃ outputs, construct c keys values = some outputs ∧ outputs[i]? = some (values k) ∧
      result k (values k) := by
  have mem := List.mem_of_getElem? atIndex
  refine ⟨_, (sources_iff _).mp ok _ perm α values, ?_, compatible k mem _ (admitted k (declared k mem))⟩
  rw [List.getElem?_map, atIndex]
  rfl

end Rbs.KeywordReaders
