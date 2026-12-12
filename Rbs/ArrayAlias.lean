import Rbs.ArrayConvert

/-! A provider returns the input array, and the client appends to this
array or to a fresh copy of the same snapshot.
Only the original element contract is observed after the append. -/
namespace Rbs.ArrayAlias
open Reader (Domain Return)
open GenericArray (Fits Includes store)

def original (shared : Bool) (xs : Tuple.Values) (v : Return) : Tuple.Values :=
  if shared then store xs xs.length v else xs

def conforms (d : Domain) (xs : Tuple.Values) : Bool :=
  xs.all fun v => decide (Rbs.Accepts d.field v.row)

theorem conforms_iff (d : Domain) (xs : Tuple.Values) :
    conforms d xs = true ↔ Fits d xs := by
  simp [conforms, Fits, Reader.accepts_iff]

def Preserves (shared : Bool) (a b : Domain) : Prop :=
  ∀ xs, Fits a xs → ∀ v, Reader.Accepts b v → Fits a (original shared xs v)

theorem original_iff (shared : Bool) (a : Domain) (xs : Tuple.Values) (h : Fits a xs) (v : Return) :
    Fits a (original shared xs v) ↔ (shared = true → Reader.Accepts a v) := by
  cases shared <;> simp [original, h, GenericArray.store_iff h]

theorem preserves_iff (shared : Bool) (a b : Domain) :
    Preserves shared a b ↔ (shared = true → Includes b a) := by
  rw [← GenericArray.read_iff, Tuple.miss_none]
  constructor
  · intro h alias v hv
    exact (original_iff _ _ [] (by simp [Fits]) _).mp (h [] (by simp [Fits]) v hv) alias
  · intro h xs hx v hv
    exact (original_iff _ _ _ hx _).mpr fun alias => h alias v hv

def check (shared : Bool) (a b u : Domain) : Bool :=
  ArrayConvert.check (.array b) (some u) &&
    (GenericArray.witness (if shared then .append else .read) a b).isNone

theorem check_iff (shared : Bool) (a b u : Domain) :
    check shared a b u = true ↔
    ArrayConvert.Spec (.array b) u ∧ Includes a b ∧ Preserves shared a b := by
  rw [check, Bool.and_eq_true, ArrayConvert.forward_iff, Option.isNone_iff_eq_none,
    GenericArray.witness_none_iff]
  have copy : Preserves false a b := (preserves_iff ..).mpr (by simp)
  cases shared
  · simp [GenericArray.Spec, copy]
  · simp [GenericArray.Spec, Preserves, original, GenericArray.offset]

/-- A single prohibited value breaks every originally valid array. -/
theorem shared_witness {a b : Domain} {v : Return} (h : Tuple.miss b a = some v) :
    Reader.Accepts b v ∧ ∀ xs, Fits a xs → ¬Fits a (original true xs v) := by
  obtain ⟨hv, bad⟩ := Tuple.miss_some h
  exact ⟨hv, fun xs hx after => bad ((original_iff true a xs hx v).mp after rfl)⟩

end Rbs.ArrayAlias
