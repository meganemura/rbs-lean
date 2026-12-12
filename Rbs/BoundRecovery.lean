import Rbs.Reader

/-! Two explicit arguments P and B. The first has a fixed upper bound.
The second can depend on P or have a separate fixed bound. -/
namespace Rbs.BoundRecovery
open Reader

inductive Upper where
  | previous
  | fixed (d : Domain)

/-- A pending variable and a permissive recovery type have different
operational behavior. Neither supplies a comparison with a concrete bound. -/
inductive Operand where
  | pending
  | recovered
  | concrete (d : Domain)

def fits (a b : Domain) := Rbs.checkSpec a.field b.field

def raw (u : Upper) (p : Domain) : Domain :=
  match u with
  | .previous => p
  | .fixed d => d

def operand (apply : Bool) (u : Upper) (cap p : Domain) : Operand :=
  match u with
  | .fixed d => .concrete d
  | .previous =>
    if !apply then .pending
    else if fits p cap then .concrete p else .recovered

def proceeds (o : Operand) (b : Domain) : Bool :=
  match o with
  | .pending => false
  | .recovered => true
  | .concrete d => fits b d

def evidence (o : Operand) (b : Domain) : Option Bool :=
  match o with
  | .concrete d => some (fits b d)
  | _ => none

def Valid (u : Upper) (cap p b : Domain) : Prop :=
  (∀ v, Reader.Accepts p v → Reader.Accepts cap v) ∧
  (∀ v, Reader.Accepts b v → Reader.Accepts (raw u p) v)

/-- Recovery preserves the joint decision when the first result is kept. -/
theorem valid_iff (u : Upper) (cap p b : Domain) :
    (fits p cap && proceeds (operand true u cap p) b) = true ↔ Valid u cap p b := by
  unfold Valid
  rw [← inclusion_iff, ← inclusion_iff]
  change _ ↔ fits p cap = true ∧ fits b (raw u p) = true
  cases u <;> cases h : fits p cap <;> simp [raw, operand, h, proceeds]

/-- After a successful second comparison, a failing first check is
exactly what prevents acceptance of the complete application. -/
theorem gap_iff (u : Upper) (cap p b : Domain)
    (success : proceeds (operand true u cap p) b = true) :
    ¬ Valid u cap p b ↔ fits p cap = false := by
  rw [← valid_iff, success]
  simp

/-- A recovery-only success occurs exactly for a dependent second
bound following an invalid prefix. Its raw comparison may still hold. -/
theorem unsupported_iff (u : Upper) (cap p b : Domain) :
    (proceeds (operand true u cap p) b = true ∧
     evidence (operand true u cap p) b = none) ↔
    u = .previous ∧ fits p cap = false := by
  cases u <;> cases h : fits p cap <;> simp [operand, h, proceeds, evidence]

/-- Every concrete comparison decides exactly the original second
constraint, even when a separate earlier constraint failed. -/
theorem supported_iff (apply : Bool) (u : Upper) (cap p b : Domain) (result : Bool) :
    evidence (operand apply u cap p) b = some result ↔
    (u = .previous → apply = true ∧ fits p cap = true) ∧
    fits b (raw u p) = result := by
  cases u <;> cases apply <;> cases h : fits p cap <;> simp [raw, operand, h, evidence]

end Rbs.BoundRecovery
