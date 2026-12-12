import Rbs.Multi
import Std.Data.TreeMap.Lemmas

/-!
Two decoded maps specify their own rows. The caller does not supply paired
fields, an ordering convention, or a proof that a key is present.
-/
namespace Rbs.Alignment

open Std.TreeMap

abbrev Fields := Std.TreeMap String Record

def Accepts (m : Fields) (row : String → Row) : Prop :=
  ∀ k (hk : k ∈ m), Rbs.Accepts m[k] (row k)

def Spec (s t : Fields) : Prop :=
  ∀ row, Accepts s row → Accepts t row

def SameKeys (s t : Fields) : Prop :=
  ∀ k, k ∈ s ↔ k ∈ t

private def sameKeys (s t : Fields) : Bool :=
  s.keys.all t.contains && t.keys.all s.contains

theorem sameKeys_iff (s t : Fields) : sameKeys s t = true ↔ SameKeys s t := by
  simp only [sameKeys, Bool.and_eq_true, List.all_eq_true, mem_keys, contains_iff_mem]
  exact ⟨fun ⟨a, b⟩ k => ⟨a k, b k⟩, fun h => ⟨fun k => (h k).mp, fun k => (h k).mpr⟩⟩

instance (s t : Fields) : Decidable (SameKeys s t) :=
  decidable_of_iff _ (sameKeys_iff s t)

/-- Pair by name using membership proofs so no fallback value is possible. -/
def align (s t : Fields) (h : SameKeys s t) : List Multi.Field :=
  s.keys.attach.map fun ⟨k, hk⟩ =>
    let hs := mem_keys.mp hk
    ⟨k, s[k]'hs, t[k]'((h k).mp hs)⟩

theorem aligned_keys {s t : Fields} (h : SameKeys s t) :
    (align s t h).map Multi.Field.key = s.keys := by
  simp [align, List.map_map, Function.comp_def]

theorem aligned_unique {s t : Fields} (h : SameKeys s t) :
    ((align s t h).map Multi.Field.key).Nodup := by
  rw [aligned_keys h]
  exact nodup_keys

theorem aligned_field {s t : Fields} (h : SameKeys s t) (f : Multi.Field) :
    f ∈ align s t h ↔ s[f.key]? = some f.source ∧ t[f.key]? = some f.target := by
  simp only [align, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨getElem?_eq_some_getElem _, getElem?_eq_some_getElem _⟩
  · simp only [Std.TreeMap.getElem?_eq_some_iff]
    rintro ⟨⟨hs, es⟩, ⟨ht, et⟩⟩
    exact ⟨⟨f.key, mem_keys.mpr hs⟩, by simp [es, et]⟩

theorem source_iff {s t : Fields} (h : SameKeys s t) (row : String → Row) :
    Multi.Accepts Multi.Field.source (align s t h) row ↔ Accepts s row := by
  simp only [Multi.Accepts, align, List.forall_mem_map]
  simp [Accepts]

theorem target_iff {s t : Fields} (h : SameKeys s t) (row : String → Row) :
    Multi.Accepts Multi.Field.target (align s t h) row ↔ Accepts t row := by
  simp only [Multi.Accepts, align, List.forall_mem_map]
  simp [Accepts]
  exact ⟨fun a k hk => a k ((h k).mpr hk), fun a k hk => a k ((h k).mp hk)⟩

theorem aligned_wf {s t : Fields} (h : SameKeys s t) :
    Multi.WellFormed (align s t h) := by
  intro f hf g hg eq
  obtain ⟨af, bf⟩ := (aligned_field h f).mp hf
  obtain ⟨ag, bg⟩ := (aligned_field h g).mp hg
  rw [eq, ag] at af
  rw [eq, bg] at bf
  cases f
  cases g
  simp_all

/-- Alignment already supplies well-formed fields. Avoid a second, quadratic
    validation of the pairs. Mismatched key sets are outside this model. -/
def verdict (s t : Fields) : Option (List Multi.Failure) :=
  if h : SameKeys s t then some (Multi.failures (align s t h)) else none

theorem input_error_iff (s t : Fields) : verdict s t = none ↔ ¬ SameKeys s t := by
  unfold verdict
  split <;> simp_all

theorem verdict_iff (s t : Fields) :
    verdict s t = some [] ↔ SameKeys s t ∧ Spec s t := by
  unfold verdict
  split
  · rename_i h
    have iff := Multi.checkSpec_iff (aligned_wf h)
    simp only [Multi.checkSpec, List.isEmpty_iff, Multi.Spec, source_iff h, target_iff h] at iff
    simpa [Spec, h] using iff
  · simp_all

/-- Fill unrelated keys directly from the decoded source, by name. -/
def sample (s : Fields) (key : String) : Row :=
  match s[key]? with
  | some t => t.sample
  | none => .missing

theorem sample_accepts (s : Fields) : Accepts s (sample s) := by
  intro k hk
  unfold sample
  rw [getElem?_eq_some_getElem hk]
  exact Rbs.sample_accepts _

theorem verdict_witness {s t : Fields} {ds : List Multi.Failure}
    (v : verdict s t = some ds) {d : Multi.Failure} (mem : d ∈ ds) :
    Accepts s (d.witness (sample s)) ∧ ¬ Accepts t (d.witness (sample s)) := by
  unfold verdict at v
  split at v
  · rename_i h
    cases Option.some.inj v
    have valid := (source_iff h _).mpr (sample_accepts s)
    simpa only [source_iff h, target_iff h] using Multi.failure_witness (aligned_wf h) mem valid
  · contradiction

end Rbs.Alignment
