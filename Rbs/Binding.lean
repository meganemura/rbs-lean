import Rbs.Reader

/-!
One positional parameter and one named keyword. An omitted argument
uses its literal default, if present. Explicit nil is a supplied value.
We check the actual values bound on this call, including any defaults
that are used. No effectful expressions or keyword splats are modeled.
-/
namespace Rbs.Binding

open Reader (Domain Return)

deriving instance DecidableEq for Return

structure Slot where
  domain : Domain
  fallback : Option Return

structure Signature where
  positional : Slot
  name : String
  keyword : Slot

structure Call where
  positional : Option Return
  keyword : Option (String × Return)
  deriving DecidableEq

inductive Bound where
  | given (value : Return)
  | defaulted (value : Return)
  deriving DecidableEq

abbrev Frame := Bound × Bound

def Bound.value : Bound → Return
  | .given x | .defaulted x => x

def Bound.supplied : Bound → Option Return
  | .given x => some x
  | .defaulted _ => none

def SlotBinds (s : Slot) (arg : Option Return) (out : Bound) : Prop :=
  Reader.Accepts s.domain out.value ∧
  match out with
  | .given x => arg = some x
  | .defaulted x => arg = none ∧ s.fallback = some x

def fill (s : Slot) (arg : Option Return) : Option Bound :=
  let value := match arg with
    | some x => some (.given x : Bound)
    | none => s.fallback.map Bound.defaulted
  value.filter fun r => decide (Rbs.Accepts s.domain.field r.value.row)

theorem fill_iff (s : Slot) (arg : Option Return) (out : Bound) :
    fill s arg = some out ↔ SlotBinds s arg out := by
  cases arg <;> cases out <;> simp [fill, SlotBinds, Option.filter_eq_some_iff,
    Reader.accepts_iff, Option.map_eq_some_iff, and_comm]

def Binds (s : Signature) (call : Call) (out : Frame) : Prop :=
  (∀ k v, call.keyword = some (k, v) → k = s.name) ∧
  SlotBinds s.positional call.positional out.1 ∧
  SlotBinds s.keyword (call.keyword.map Prod.snd) out.2

def bind (s : Signature) (call : Call) : Option Frame := do
  if call.keyword.any (fun kv => kv.1 != s.name) then none else
    return (← fill s.positional call.positional, ← fill s.keyword (call.keyword.map Prod.snd))

theorem bind_iff (s : Signature) (call : Call) (out : Frame) :
    bind s call = some out ↔ Binds s call out := by
  obtain ⟨p, k⟩ := call
  obtain ⟨x, y⟩ := out
  cases k with
  | none => simp [bind, Binds, Option.bind_eq_some_iff, fill_iff]
  | some kv =>
    obtain ⟨name, value⟩ := kv
    by_cases eq : name = s.name <;> simp [bind, Binds, eq, Option.bind_eq_some_iff, fill_iff]

theorem supplied_eq (s : Slot) (arg : Option Return) (out : Bound)
    (h : SlotBinds s arg out) : out.supplied = arg := by
  cases out <;> simp [SlotBinds, Bound.supplied] at * <;> grind

/-- The supplied arguments, including the keyword label, can be recovered
from any valid frame. Equal values can still have different origins. -/
theorem recover (s : Signature) (call : Call) (out : Frame) (h : Binds s call out) :
    Call.mk out.1.supplied (out.2.supplied.map fun v => (s.name, v)) = call := by
  rw [supplied_eq _ _ _ h.2.1, supplied_eq _ _ _ h.2.2]
  obtain ⟨p, k⟩ := call
  cases k with
  | none => rfl
  | some kv =>
    obtain ⟨name, value⟩ := kv
    have he := h.1 name value rfl
    subst name
    rfl

inductive Verdict where
  | invalid
  | preserved (out : Frame)
  | changed (before after : Frame)
  deriving DecidableEq

def check (s : Signature) (a b : Call) : Verdict :=
  match bind s a, bind s b with
  | some x, some y => if x = y then .preserved x else .changed x y
  | _, _ => .invalid

theorem preserved_iff (s : Signature) (a b : Call) (x : Frame) :
    check s a b = .preserved x ↔ Binds s a x ∧ Binds s b x := by
  rw [← bind_iff, ← bind_iff]
  unfold check
  cases bind s a <;> cases bind s b <;> simp
  split <;> grind

theorem changed_iff (s : Signature) (a b : Call) (x y : Frame) :
    check s a b = .changed x y ↔ Binds s a x ∧ Binds s b y ∧ x ≠ y := by
  rw [← bind_iff, ← bind_iff]
  unfold check
  cases bind s a <;> cases bind s b <;> simp
  split <;> grind

theorem invalid_iff (s : Signature) (a b : Call) :
    check s a b = .invalid ↔ (¬ ∃ x, Binds s a x) ∨ (¬ ∃ y, Binds s b y) := by
  simp only [← bind_iff, check]
  cases bind s a <;> cases bind s b <;> simp
  split <;> simp

theorem same_arguments (s : Signature) (a b : Call) (x : Frame) :
    check s a b = .preserved x ↔ Binds s a x ∧ a = b := by
  rw [preserved_iff]
  exact ⟨fun ⟨ha, hb⟩ => ⟨ha, (recover s a x ha).symm.trans (recover s b x hb)⟩,
    fun ⟨ha, eq⟩ => ⟨ha, eq ▸ ha⟩⟩

def values (x : Frame) : Return × Return := (x.1.value, x.2.value)

/-- When a keyword becomes a positional argument, equal resulting
values hide the shift precisely when both defaults equal the input. -/
theorem defaults_hide_iff (p k v : Return) :
    values (.defaulted p, .given v) = values (.given v, .defaulted k) ↔
      p = v ∧ v = k := by
  simp [values, Bound.value]

end Rbs.Binding
