/-!
Substitution for scalar expressions. For a source literal, test the literal.
For a source base type, choose a value beyond every target literal of that
kind. If the target admits that value it must admit the entire base type.
-/
namespace Rbs

inductive Scalar where
  | integer
  | string
  deriving DecidableEq

namespace ScalarExpr

inductive Value where
  | integer (n : Int)
  | string (s : String)
  deriving DecidableEq

def Value.kind : Value → Scalar
  | .integer _ => .integer
  | .string _ => .string

inductive Expr where
  | integer
  | string
  | literal (value : Value)
  | union (left right : Expr)
  deriving DecidableEq

def Accepts : Expr → Value → Prop
  | .integer, v => v.kind = .integer
  | .string, v => v.kind = .string
  | .literal w, v => v = w
  | .union a b, v => Accepts a v ∨ Accepts b v

instance decidableAccepts (t : Expr) (v : Value) : Decidable (Accepts t v) :=
  match t with
  | .integer => inferInstanceAs (Decidable (v.kind = .integer))
  | .string => inferInstanceAs (Decidable (v.kind = .string))
  | .literal w => inferInstanceAs (Decidable (v = w))
  | .union a b =>
    letI := decidableAccepts a v
    letI := decidableAccepts b v
    inferInstanceAs (Decidable (Accepts a v ∨ Accepts b v))

def Spec (source target : Expr) : Prop :=
  ∀ v, Accepts source v → Accepts target v

-- Keep the two measures separate. A large integer literal must not cause
-- allocation of an equally long string.
private def intSize : Value → Nat
  | .integer n => n.natAbs
  | .string _ => 0

private def strSize : Value → Nat
  | .integer _ => 0
  | .string s => s.length

private def bound (size : Value → Nat) : Expr → Nat
  | .literal v => size v + 1
  | .union a b => max (bound size a) (bound size b)
  | _ => 0

/-- Beyond the literal bound, only a base type can explain acceptance. -/
private theorem beyond (size : Value → Nat) (target : Expr) (fresh v : Value)
    (kind : fresh.kind = v.kind) (large : bound size target ≤ size fresh)
    (accepted : Accepts target fresh) : Accepts target v := by
  induction target with
  | integer | string => simpa [Accepts, kind] using accepted
  | literal w =>
    change fresh = w at accepted
    subst w
    exact (Nat.not_succ_le_self (size fresh) large).elim
  | union a b ih₁ ih₂ =>
    exact Or.imp (ih₁ (Nat.le_trans (Nat.le_max_left _ _) large))
      (ih₂ (Nat.le_trans (Nat.le_max_right _ _) large)) accepted

def observations : Expr → Expr → List Value
  | .integer, t => [.integer (bound intSize t)]
  | .string, t => [.string (String.mk (List.replicate (bound strSize t) 's'))]
  | .literal v, _ => [v]
  | .union a b, t => observations a t ++ observations b t

theorem observed_source (s t : Expr) (v : Value) (mem : v ∈ observations s t) :
    Accepts s v := by
  induction s with
  | integer | string | literal =>
    simp [observations] at mem
    subst v
    rfl
  | union a b ih₁ ih₂ => exact Or.imp ih₁ ih₂ (List.mem_append.mp mem)

theorem observations_iff (s t : Expr) :
    (∀ v ∈ observations s t, Accepts t v) ↔ Spec s t := by
  refine ⟨?_, fun h v mem => h v (observed_source s t v mem)⟩
  induction s with
  | integer =>
    intro passes v hv
    exact beyond intSize t (.integer (bound intSize t)) v (Eq.symm hv)
      (by simp [intSize]) (passes _ (by simp [observations]))
  | string =>
    intro passes v hv
    exact beyond strSize t (.string (String.mk (List.replicate (bound strSize t) 's'))) v
      (Eq.symm hv) (by simp [strSize]) (passes _ (by simp [observations]))
  | literal w =>
    intro passes v hv
    exact passes v (by simp [observations, show v = w from hv])
  | union a b ih₁ ih₂ =>
    intro passes v hv
    obtain ⟨left, right⟩ := List.forall_mem_append.mp passes
    exact Or.elim hv (ih₁ left v) (ih₂ right v)

def witness (s t : Expr) : Option Value :=
  (observations s t).find? fun v => decide (¬ Accepts t v)

def checkSpec (s t : Expr) : Bool :=
  (witness s t).isNone

theorem witness_none_iff (s t : Expr) :
    witness s t = none ↔ Spec s t := by
  simp [witness, List.find?_eq_none, ← observations_iff]

theorem checkSpec_iff (s t : Expr) : checkSpec s t = true ↔ Spec s t := by
  rw [checkSpec, Option.isNone_iff_eq_none, witness_none_iff]

theorem witness_valid {s t : Expr} {v : Value} (h : witness s t = some v) :
    Accepts s v ∧ ¬ Accepts t v := by
  unfold witness at h
  have found := List.find?_some h
  exact ⟨observed_source s t v (List.mem_of_find?_eq_some h), of_decide_eq_true found⟩

theorem witness_some_iff (s t : Expr) :
    (witness s t).isSome = true ↔ ∃ v, Accepts s v ∧ ¬ Accepts t v := by
  cases h : witness s t with
  | none =>
    have spec := (witness_none_iff s t).mp h
    exact ⟨by simp, fun ⟨v, hs, ht⟩ => (ht (spec v hs)).elim⟩
  | some v => exact ⟨fun _ => ⟨v, witness_valid h⟩, fun _ => rfl⟩

-- Every expression has a value: unions have two branches and no empty case.
def sample : Expr → Value
  | .integer => .integer 0
  | .string => .string "s"
  | .literal v => v
  | .union a _ => sample a

theorem sample_accepts (s : Expr) : Accepts s (sample s) := by
  induction s with
  | integer | string | literal => rfl
  | union a b ih _ => exact Or.inl ih

/-- Keep the traditional base-type example when it already distinguishes
    the two types. A narrower union may require another branch or fresh value. -/
def probe (s t : Expr) : Value :=
  if Accepts t (sample s) then (witness s t).getD (sample s) else sample s

theorem probe_iff (s t : Expr) :
    Accepts s (probe s t) ∧ (Accepts t (probe s t) ↔ Spec s t) := by
  unfold probe
  split
  · rename_i accepted
    cases hw : witness s t with
    | none => exact ⟨sample_accepts s, iff_of_true accepted ((witness_none_iff s t).mp hw)⟩
    | some v =>
      have ⟨hs, ht⟩ := witness_valid hw
      exact ⟨hs, iff_of_false ht (fun spec => ht (spec v hs))⟩
  · rename_i rejected
    have hs := sample_accepts s
    exact ⟨hs, iff_of_false rejected (fun spec => rejected (spec _ hs))⟩

end ScalarExpr

def Scalar.toExpr : Scalar → ScalarExpr.Expr
  | .integer => .integer
  | .string => .string

instance : Coe Scalar ScalarExpr.Expr := ⟨Scalar.toExpr⟩

end Rbs
