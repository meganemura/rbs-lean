import Rbs.KeywordReaders
import Rbs.GenericReader

/-!
A single read after a direct constructor. Resolve the field's actual
source keyword, instantiate its input variable and the reader's output
variable independently, then compare their interpretations.
-/
namespace Rbs.ConstructedReader

open KeywordReaders (Constructor construct sources)
open GenericReader (Reader instantiate)
variable {T V U : Type}

def atIndex (xs : Option (List α)) (i : Nat) : Option α := xs.bind (·[i]?)

def read (c : Constructor) (i : Nat) (keys : List String) (values : String → V) :=
  atIndex (construct c keys values) i

variable {c : Constructor} {i : Nat} {source : String}

theorem from_source (origin : atIndex (sources c) i = some source)
    {keys : List String} (perm : c.parameters.Perm keys) (values : String → V) :
    read c i keys values = some (values source) := by
  unfold read
  rw [KeywordReaders.execute_sources c perm]
  obtain ⟨xs, eq, atSource⟩ := Option.bind_eq_some_iff.mp origin
  unfold atIndex
  rw [eq]
  simp [atSource]

theorem identity_iff (origin : atIndex (sources c) i = some source) (key : String) :
    (∀ keys, c.parameters.Perm keys → ∀ (V : Type) (values : String → V),
      read c i keys values = some (values key)) ↔ source = key := by
  constructor
  · intro h
    specialize h _ (.refl _) String id
    rw [from_source origin (.refl _) id] at h
    exact Option.some.inj h
  · rintro rfl keys perm _ values
    exact from_source origin perm values

def Accepts (d : Reader) (parent : String) (args : List T) (meaning : T → V → Prop) (v : V) : Prop :=
  ∃ j pred, instantiate d parent (args.map meaning) = some (j, pred) ∧ pred v

private theorem accepts_iff {d : Reader} {parent : String} {args : List T} {j : Nat} {t : T}
    (slot : instantiate d parent args = some (j, t)) (meaning : T → V → Prop) (v : V) :
    Accepts d parent args meaning v ↔ meaning t v := by
  unfold Accepts
  rw [GenericReader.interpret, slot]
  simp [and_assoc]

/-- The premise is conformance of the *actual source* keyword. Other
inputs are unconstrained because this reader depends only on that value. -/
def Transfers (c : Constructor) (i : Nat) (source : String) (input output : Reader)
    (parent : String) (args : List T) : Prop :=
  ∀ keys, c.parameters.Perm keys →
    ∀ (V : Type) (meaning : T → V → Prop) (values : String → V),
      Accepts input parent args meaning (values source) →
      ∃ v, read c i keys values = some v ∧ Accepts output parent args meaning v

variable {input output : Reader} {parent : String} {args : List T} {j k : Nat} {a b : T}

/-- Equal arguments are necessary when quantifying over *all*
interpretations. A particular subtyping relation can admit more cases. -/
theorem transfer_iff (origin : atIndex (sources c) i = some source)
    (inSlot : instantiate input parent args = some (j, a))
    (outSlot : instantiate output parent args = some (k, b)) :
    Transfers c i source input output parent args ↔ a = b := by
  constructor
  · intro h
    obtain ⟨v, eq, outputOk⟩ := h _ (.refl _) T Eq (fun _ => a)
      ((accepts_iff inSlot Eq a).mpr rfl)
    rw [from_source origin (.refl _) _] at eq
    cases eq
    exact ((accepts_iff outSlot Eq a).mp outputOk).symm
  · rintro rfl keys perm V meaning values accepted
    exact ⟨_, from_source origin perm values,
      (accepts_iff outSlot meaning _).mpr ((accepts_iff inSlot meaning _).mp accepted)⟩

private theorem reinstantiate {d : Reader} (slot : instantiate d parent args = some (j, a))
    (xs : List U) (len : xs.length = args.length) :
    (instantiate d parent xs).map Prod.snd = xs[j]? := by
  obtain ⟨owner, unique, arity, bound, atArg⟩ := (GenericReader.instantiate_iff ..).mp slot
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atArg
  have ok : j < xs.length := len.symm ▸ lt
  have h := (GenericReader.instantiate_iff d parent xs j xs[j]).mpr
    ⟨owner, unique, arity.trans len.symm, bound, List.getElem?_eq_some_iff.mpr ⟨ok, rfl⟩⟩
  rw [h, List.getElem?_eq_some_iff.mpr ⟨ok, rfl⟩]
  rfl

theorem all_arguments_iff (inSlot : instantiate input parent args = some (j, a))
    (outSlot : instantiate output parent args = some (k, b)) :
    (∀ (U : Type) (xs : List U), xs.length = args.length →
      (instantiate input parent xs).map Prod.snd = (instantiate output parent xs).map Prod.snd) ↔ j = k := by
  constructor
  · intro h
    have len := List.length_range (n := args.length)
    specialize h Nat _ len
    rw [reinstantiate inSlot _ len, reinstantiate outSlot _ len] at h
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp ((GenericReader.instantiate_iff ..).mp inSlot).2.2.2.2
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp ((GenericReader.instantiate_iff ..).mp outSlot).2.2.2.2
    simpa [List.getElem?_eq_getElem, hj, hk] using h
  · rintro rfl U xs len
    rw [reinstantiate inSlot xs len, reinstantiate outSlot xs len]

/-- Successful routing and matching slots guarantee both identity and
result conformance, conditional on an admitted input. -/
theorem reader_sound (origin : atIndex (sources c) i = some source)
    (routed : c.readers[i]? = some source)
    (inSlot : instantiate input parent args = some (j, a))
    (outSlot : instantiate output parent args = some (j, b))
    {keys : List String} (perm : c.parameters.Perm keys) (meaning : T → V → Prop)
    (values : String → V) (accepted : Accepts input parent args meaning (values source)) :
    ∃ key, c.readers[i]? = some key ∧ read c i keys values = some (values key) ∧
      Accepts output parent args meaning (values key) := by
  have eq := (all_arguments_iff inSlot outSlot).mpr rfl T args rfl
  rw [inSlot, outSlot] at eq
  have same : a = b := Option.some.inj eq
  have transfers := (transfer_iff origin inSlot outSlot).mpr same
  obtain ⟨v, result, out⟩ := transfers keys perm V meaning values accepted
  rw [from_source origin perm] at result
  cases result
  exact ⟨_, routed, from_source origin perm values, out⟩

end Rbs.ConstructedReader
