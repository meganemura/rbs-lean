import Rbs.Binding

/-!
A single signature with one positional and one named parameter.
A slot can be omitted exactly when it is optional. No Ruby defaults
are evaluated here. Calls and counterexamples reuse Binding.Call.
-/
namespace Rbs.CallShape

open Binding (Call)
open Reader (Domain Return)

structure Contract where
  positional : Record
  name : String
  keyword : Record
  result : Domain

def row : Option Return → Row
  | none => .missing
  | some v => v.row

def Calls (m : Contract) (c : Call) : Prop :=
  Accepts m.positional (row c.positional) ∧
  Accepts m.keyword (row (c.keyword.map Prod.snd)) ∧
  ∀ key v, c.keyword = some (key, v) → key = m.name

def Spec (replacement required : Contract) : Prop :=
  ∀ c, Calls required c →
    Calls replacement c ∧ ∀ v, Reader.Accepts replacement.result v → Reader.Accepts required.result v

private def arg : Row → Option Return
  | .missing => none
  | .nilValue => some .nilValue
  | .integer n => some (.scalar (.integer n))
  | .string s => some (.scalar (.string s))

private theorem row_arg (r : Row) : row (arg r) = r := by cases r <;> rfl

def call (m : Contract) (p k : Row) : Call :=
  ⟨arg p, (arg k).map (fun v => (m.name, v))⟩

theorem calls_iff (m n : Contract) (p k : Row) :
    Calls n (call m p k) ↔
      Accepts n.positional p ∧ Accepts n.keyword k ∧ (k ≠ .missing → m.name = n.name) := by
  unfold Calls call
  simp only [row_arg]
  cases k <;> simp [arg, row, Reader.Return.row, Row.present]

theorem accepts_call (m : Contract) (p k : Row)
    (hp : Accepts m.positional p) (hk : Accepts m.keyword k) :
    Calls m (call m p k) :=
  (calls_iff ..).mpr ⟨hp, hk, fun _ => rfl⟩

def sample (m : Contract) : Call := call m m.positional.sample m.keyword.sample

theorem sample_valid (m : Contract) : Calls m (sample m) :=
  accepts_call _ _ _ (sample_accepts _) (sample_accepts _)

private theorem present (r : Record) : r.sample ≠ .missing := by
  unfold Record.sample
  cases ScalarExpr.sample r.scalar <;> simp [Row.present]

/-- Parameter inclusion is contravariant, result inclusion covariant.
Even an optional keyword can be supplied, so its label must agree. -/
theorem spec_iff (a b : Contract) :
    Spec a b ↔ b.name = a.name ∧ Rbs.Spec b.positional a.positional ∧
      Rbs.Spec b.keyword a.keyword ∧ Rbs.Spec a.result.field b.result.field := by
  rw [← checkSpec_iff a.result.field b.result.field, Reader.inclusion_iff]
  constructor
  · intro h
    obtain ⟨accepted, result⟩ := h _ (sample_valid b)
    refine ⟨((calls_iff ..).mp accepted).2.2 (present _), ?_, ?_, result⟩
    · intro p hp
      exact ((calls_iff ..).mp (h _ (accepts_call b p _ hp (sample_accepts _))).1).1
    · intro k hk
      exact ((calls_iff ..).mp (h _ (accepts_call b _ k (sample_accepts _) hk)).1).2.1
  · rintro ⟨label, pos, kw, result⟩ c ⟨hp, hk, name⟩
    exact ⟨⟨pos _ hp, kw _ hk, fun key v eq => (name key v eq).trans label⟩, result⟩

inductive Issue where
  | label
  | positional (reason : Reason)
  | keyword (reason : Reason)
  | result

structure Witness where
  issue : Issue
  args : Call
  result : Option Return

def Invalidates (a b : Contract) (w : Witness) : Prop :=
  Calls b w.args ∧
    match w.result with
    | none => ¬ Calls a w.args
    | some v => Calls a w.args ∧ Reader.Accepts a.result v ∧ ¬ Reader.Accepts b.result v

private def diff (x y : Record) : Option Reason := (failures x y).head?

private theorem diff_none (x y : Record) : diff x y = none ↔ Rbs.Spec x y := by
  simp [diff, ← checkSpec_iff, checkSpec]

private theorem diff_some {x y : Record} {r : Reason} (h : diff x y = some r) :
    Accepts x (r.witness x y) ∧ ¬ Accepts y (r.witness x y) :=
  (failure_iff ..).mp (List.mem_of_mem_head? h)

def witness (a b : Contract) : Option Witness :=
  if b.name ≠ a.name then some ⟨.label, sample b, none⟩
  else match diff b.positional a.positional with
  | some r => some ⟨.positional r, call b (r.witness b.positional a.positional) b.keyword.sample, none⟩
  | none => match diff b.keyword a.keyword with
    | some r => some ⟨.keyword r, call b b.positional.sample (r.witness b.keyword a.keyword), none⟩
    | none => (diff a.result.field b.result.field).map fun r =>
      ⟨.result, sample b, arg (r.witness a.result.field b.result.field)⟩

theorem witness_none_iff (a b : Contract) : witness a b = none ↔ Spec a b := by
  rw [spec_iff, ← diff_none, ← diff_none, ← diff_none]
  unfold witness
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

private theorem result_valid (a b : Domain) (r : Row)
    (ha : Accepts a.field r) (hb : ¬ Accepts b.field r) :
    ∃ v, arg r = some v ∧ Reader.Accepts a v ∧ ¬ Reader.Accepts b v := by
  cases r with
  | missing => contradiction
  | nilValue => exact ⟨.nilValue, rfl, ha, hb⟩
  | integer n => exact ⟨.scalar (.integer n), rfl, ha, hb⟩
  | string s => exact ⟨.scalar (.string s), rfl, ha, hb⟩

theorem witness_valid {a b : Contract} {w : Witness} (h : witness a b = some w) :
    Invalidates a b w := by
  unfold witness at h
  split at h
  · rename_i ne
    cases h
    exact ⟨sample_valid b, fun ok => ne (((calls_iff ..).mp ok).2.2 (present _))⟩
  · rename_i eq
    split at h
    · rename_i r hr
      cases h
      obtain ⟨ok, bad⟩ := diff_some hr
      exact ⟨accepts_call _ _ _ ok (sample_accepts _), fun v => bad ((calls_iff ..).mp v).1⟩
    · rename_i hp
      split at h
      · rename_i r hr
        cases h
        obtain ⟨ok, bad⟩ := diff_some hr
        exact ⟨accepts_call _ _ _ (sample_accepts _) ok, fun v => bad ((calls_iff ..).mp v).2.1⟩
      · rename_i hk
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ok, bad⟩ := diff_some hr
        obtain ⟨v, hv, ha, hb⟩ := result_valid a.result b.result _ ok bad
        refine ⟨sample_valid b, ?_⟩
        simp only [hv]
        exact ⟨(calls_iff ..).mpr ⟨(diff_none ..).mp hp _ (sample_accepts _),
          (diff_none ..).mp hk _ (sample_accepts _), fun _ => Decidable.byContradiction eq⟩, ha, hb⟩


/-- A Ruby default must fit its declared domain for every omitted
argument to pass the concrete binding check. -/
def ValidDefault (s : Binding.Slot) : Prop :=
  ∀ v, s.fallback = some v → Reader.Accepts s.domain v

def slot (s : Binding.Slot) : Record :=
  { s.domain.field with required := s.fallback.isNone }

def fromBinding (s : Binding.Signature) (result : Domain) : Contract :=
  ⟨slot s.positional, s.name, slot s.keyword, result⟩

private theorem slot_iff (s : Binding.Slot) (valid : ValidDefault s) (value : Option Return) :
    Accepts (slot s) (row value) ↔ ∃ out, Binding.SlotBinds s value out := by
  cases value with
  | none =>
    constructor
    · intro h
      cases hv : s.fallback with
      | none => simp [slot, row, Accepts, hv] at h
      | some v => exact ⟨.defaulted v, valid v hv, rfl, hv⟩
    · rintro ⟨out, ok⟩
      cases out with
      | given v => exact False.elim (Option.noConfusion ok.2)
      | defaulted v => simp [slot, row, Accepts, ok.2.2]
  | some v =>
    have eq : Accepts (slot s) (row (some v)) ↔ Reader.Accepts s.domain v := by
      rw [← Reader.accepts_iff]
      cases v with
      | nilValue => rfl
      | scalar x => cases x <;> rfl
    rw [eq]
    exact ⟨fun h => ⟨.given v, h, rfl⟩, by
      rintro ⟨out, ok⟩
      cases out <;> simp [Binding.SlotBinds, Binding.Bound.value] at ok <;> grind⟩

theorem binding_iff (s : Binding.Signature) (result : Domain) (c : Call)
    (pos : ValidDefault s.positional) (kw : ValidDefault s.keyword) :
    Calls (fromBinding s result) c ↔ ∃ frame, Binding.bind s c = some frame := by
  simp only [Calls, fromBinding, slot_iff _ pos, slot_iff _ kw, Binding.bind_iff, Binding.Binds]
  exact ⟨fun ⟨⟨p, hp⟩, ⟨k, hk⟩, label⟩ => ⟨(p, k), label, hp, hk⟩,
    fun ⟨f, label, hp, hk⟩ => ⟨⟨f.1, hp⟩, ⟨f.2, hk⟩, label⟩⟩

end Rbs.CallShape
