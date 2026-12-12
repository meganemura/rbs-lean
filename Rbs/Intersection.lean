import Rbs.ScalarExpr

/-!
An intersection may be empty. Decide membership directly on a syntax tree,
without distributing intersections over unions or assuming an inhabitant.
-/
namespace Rbs.Intersection

open ScalarExpr (Value intSize strSize)

inductive Expr where
  | atom (t : ScalarExpr.Expr)
  | union (a b : Expr)
  | intersection (a b : Expr)

def Accepts : Expr → Value → Prop
  | .atom t, v => ScalarExpr.Accepts t v
  | .union a b, v => Accepts a v ∨ Accepts b v
  | .intersection a b, v => Accepts a v ∧ Accepts b v

instance decidableAccepts (t : Expr) (v : Value) : Decidable (Accepts t v) :=
  match t with
  | .atom x => ScalarExpr.decidableAccepts x v
  | .union a b =>
    letI := decidableAccepts a v
    letI := decidableAccepts b v
    inferInstanceAs (Decidable (Accepts a v ∨ Accepts b v))
  | .intersection a b =>
    letI := decidableAccepts a v
    letI := decidableAccepts b v
    inferInstanceAs (Decidable (Accepts a v ∧ Accepts b v))

def Spec (s t : Expr) : Prop :=
  ∀ v, Accepts s v → Accepts t v

private def atomLiterals : ScalarExpr.Expr → List Value
  | .integer | .string => []
  | .literal v => [v]
  | .union a b => atomLiterals a ++ atomLiterals b

def literals : Expr → List Value
  | .atom x => atomLiterals x
  | .union a b | .intersection a b => literals a ++ literals b

/-- A test can inspect only the kind of a value and equality with a listed literal. -/
private theorem atom_congr (a : ScalarExpr.Expr) (v w : Value) (kind : v.kind = w.kind)
    (same : ∀ x ∈ atomLiterals a, v = x ↔ w = x) :
    ScalarExpr.Accepts a v ↔ ScalarExpr.Accepts a w := by
  induction a with
  | integer | string => simp [ScalarExpr.Accepts, kind]
  | literal x => exact same x (by simp [atomLiterals])
  | union a b ih₁ ih₂ =>
    obtain ⟨left, right⟩ := List.forall_mem_append.mp same
    exact or_congr (ih₁ left) (ih₂ right)

theorem accepts_congr (e : Expr) (v w : Value) (kind : v.kind = w.kind)
    (same : ∀ x ∈ literals e, v = x ↔ w = x) :
    Accepts e v ↔ Accepts e w := by
  induction e with
  | atom t => exact atom_congr t v w kind same
  | union a b ih₁ ih₂ =>
    obtain ⟨left, right⟩ := List.forall_mem_append.mp same
    exact or_congr (ih₁ left) (ih₂ right)
  | intersection a b ih₁ ih₂ =>
    obtain ⟨left, right⟩ := List.forall_mem_append.mp same
    exact and_congr (ih₁ left) (ih₂ right)

private def bound (size : Value → Nat) : List Value → Nat
  | [] => 0
  | x :: xs => max (size x + 1) (bound size xs)

private theorem fresh (size : Value → Nat) (xs : List Value) (v : Value)
    (large : bound size xs ≤ size v) : v ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt, rest⟩ := Nat.max_le.mp large
    intro mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.not_succ_le_self _ lt
    · exact ih rest mem

def representatives (xs : List Value) : List Value :=
  xs ++ [.integer (bound intSize xs), .string (String.mk (List.replicate (bound strSize xs) 's'))]

private theorem representative (xs : List Value) (v : Value) :
    ∃ w ∈ representatives xs, v.kind = w.kind ∧ ∀ x ∈ xs, v = x ↔ w = x := by
  by_cases listed : v ∈ xs
  · exact ⟨v, List.mem_append_left _ listed, rfl, fun _ _ => Iff.rfl⟩
  have useFresh (w : Value) (freshValue : w ∉ xs) : ∀ x ∈ xs, v = x ↔ w = x :=
    fun _ hx => iff_of_false (fun e => listed (e.symm ▸ hx)) (fun e => freshValue (e.symm ▸ hx))
  cases v with
  | integer n =>
    let w := Value.integer (bound intSize xs)
    have mem : w ∈ representatives xs := by simp [w, representatives]
    exact ⟨w, mem, rfl, useFresh w (fresh intSize xs w (by simp [intSize, w]))⟩
  | string s =>
    let w := Value.string (String.mk (List.replicate (bound strSize xs) 's'))
    have mem : w ∈ representatives xs := by simp [w, representatives]
    exact ⟨w, mem, rfl, useFresh w (fresh strSize xs w (by simp [strSize, w]))⟩

def observations (s t : Expr) := representatives (literals s ++ literals t)

theorem observations_iff (s t : Expr) :
    (∀ v ∈ observations s t, Accepts s v → Accepts t v) ↔ Spec s t := by
  refine ⟨?_, fun h v _ => h v⟩
  intro transfer v hs
  obtain ⟨w, mem, kind, same⟩ := representative (literals s ++ literals t) v
  obtain ⟨left, right⟩ := List.forall_mem_append.mp same
  exact (accepts_congr t v w kind right).mpr (transfer w mem ((accepts_congr s v w kind left).mp hs))

def witness (s t : Expr) : Option Value :=
  (observations s t).find? fun v => decide (Accepts s v ∧ ¬ Accepts t v)

theorem witness_valid {s t : Expr} {v : Value} (h : witness s t = some v) :
    Accepts s v ∧ ¬ Accepts t v := by
  unfold witness at h
  have found := List.find?_some h
  exact of_decide_eq_true found

theorem witness_none_iff (s t : Expr) :
    witness s t = none ↔ Spec s t := by
  simp [witness, List.find?_eq_none, ← observations_iff]

theorem witness_some_iff (s t : Expr) :
    (witness s t).isSome = true ↔ ∃ v, Accepts s v ∧ ¬ Accepts t v := by
  cases h : witness s t with
  | none =>
    have spec := (witness_none_iff s t).mp h
    exact ⟨by simp, fun ⟨v, hs, ht⟩ => (ht (spec v hs)).elim⟩
  | some v => exact ⟨fun _ => ⟨v, witness_valid h⟩, fun _ => rfl⟩

/-- The CLI can keep its original witness selection for intersection-free inputs. -/
theorem atom_iff (s t : ScalarExpr.Expr) :
    witness (.atom s) (.atom t) = none ↔ ScalarExpr.witness s t = none := by
  rw [witness_none_iff, ScalarExpr.witness_none_iff]
  rfl

/-- Emptiness is inclusion in a known disjoint intersection. -/
def empty : Expr := .intersection (.atom .integer) (.atom .string)

theorem empty_accepts_none (v : Value) : ¬ Accepts empty v := by
  cases v <;> simp [empty, Accepts, ScalarExpr.Accepts, Value.kind]

def isEmpty (t : Expr) : Bool := (witness t empty).isNone

theorem isEmpty_iff (t : Expr) :
    isEmpty t = true ↔ ∀ v, ¬ Accepts t v := by
  rw [isEmpty, Option.isNone_iff_eq_none, witness_none_iff]
  exact ⟨fun h v hv => empty_accepts_none v (h v hv), fun h v hv => (h v hv).elim⟩

theorem empty_source {s : Expr} (h : isEmpty s = true) (t : Expr) :
    witness s t = none :=
  (witness_none_iff s t).mpr (fun v hv => ((isEmpty_iff s).mp h v hv).elim)

end Rbs.Intersection
