import Rbs.GenericArray

/-! First overload of Array.try_convert. A projects to a scalar or an
array of scalars. The later parameter U describes readable elements. -/
namespace Rbs.ArrayConvert
open Reader (Domain Return)

inductive Shape where
  | scalar (d : Domain)
  | array (element : Domain)

inductive Value where
  | scalar (v : Return)
  | array (xs : Tuple.Values)

def Accepts : Shape → Value → Prop
  | .scalar d, .scalar v => Reader.Accepts d v
  | .array d, .array xs => GenericArray.Fits d xs
  | _, _ => False

def Spec (a : Shape) (u : Domain) : Prop :=
  ∀ v, Accepts a v → Accepts (.array u) v

def witness (a : Shape) (u : Domain) : Option Value :=
  match a with
  | .scalar d => some (.scalar (Tuple.sample d))
  | .array d => (Tuple.miss d u).map (fun x => .array [x])

theorem witness_some {a : Shape} {u : Domain} {v : Value}
    (h : witness a u = some v) : Accepts a v ∧ ¬ Accepts (.array u) v := by
  cases a with
  | scalar d =>
    simp [witness] at h
    subst v
    exact ⟨Tuple.sample_ok _, id⟩
  | array d =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Accepts, GenericArray.Fits] using Tuple.miss_some hx

theorem witness_none_iff (a : Shape) (u : Domain) :
    witness a u = none ↔ Spec a u := by
  constructor
  · intro h v hv
    cases a with
    | scalar => simp [witness] at h
    | array d =>
      simp [witness] at h
      cases v with
      | scalar => contradiction
      | array xs => exact (GenericArray.read_iff d u).mp h xs hv
  · intro valid
    cases h : witness a u with
    | none => rfl
    | some v => exact False.elim ((witness_some h).2 (valid v (witness_some h).1))

/-- Pending U rejects the explicit bound check in the projected checker. -/
def check (a : Shape) (bound : Option Domain) : Bool :=
  match bound with
  | none => false
  | some u => (witness a u).isNone

theorem forward_iff (a : Shape) (u : Domain) :
    check a (some u) = true ↔ Spec a u := by
  simp [check, witness_none_iff]

theorem unresolved_iff (a : Shape) (u : Domain) :
    check a none = check a (some u) ↔ ¬ Spec a u := by
  rw [← forward_iff]
  change false = check a (some u) ↔ _
  cases check a (some u) <;> decide

end Rbs.ArrayConvert
