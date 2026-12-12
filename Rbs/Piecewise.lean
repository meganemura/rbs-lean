import Rbs.Arithmetic
import Rbs.Method

/-!
A sequence of early returns on comparisons with zero, then one
unconditional result. Branches return either nil or a pure affine
integer expression. The first matching guard wins.
-/
namespace Rbs.Piecewise

inductive Sign where
  | negative | zero | positive
  deriving DecidableEq

def sign (n : Int) : Sign :=
  if n < 0 then .negative else if n = 0 then .zero else .positive

def Sign.representative : Sign → Int
  | .negative => -1
  | .zero => 0
  | .positive => 1

theorem representative (s : Sign) : sign s.representative = s := by cases s <;> rfl

inductive Test where
  | lt | le | eq | ne | ge | gt
  deriving DecidableEq

def holds : Test → Int → Bool
  | .lt, n => decide (n < 0)
  | .le, n => decide (n ≤ 0)
  | .eq, n => decide (n = 0)
  | .ne, n => decide (n ≠ 0)
  | .ge, n => decide (n ≥ 0)
  | .gt, n => decide (n > 0)

private theorem holds_same (g : Test) {x y : Int} (h : sign x = sign y) :
    holds g x = holds g y := by
  unfold sign at h
  cases g <;> simp only [holds] <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq] <;> grind

abbrev Branch := Option Arithmetic.Expr

structure Method where
  guards : List (Test × Branch)
  last : Branch

def select (m : Method) (n : Int) : Branch :=
  match m.guards.find? (fun g => holds g.1 n) with
  | some (_, branch) => branch
  | none => m.last

theorem select_same (m : Method) {x y : Int} (h : sign x = sign y) :
    select m x = select m y := by
  have eq : (fun g : Test × Branch => holds g.1 x) = (fun g => holds g.1 y) :=
    funext fun _ => holds_same _ h
  unfold select
  rw [eq]

def value (e : Branch) (n : Int) : Option Int :=
  e.map (fun b => Arithmetic.eval b n none)

def run (m : Method) (n : Int) : Option Int := value (select m n) n

def nilSigns (m : Method) : List Sign :=
  [Sign.negative, .zero, .positive].filter fun s => (run m s.representative).isNone

theorem nil_iff (m : Method) (n : Int) : sign n ∈ nilSigns m ↔ run m n = none := by
  have mem : sign n ∈ [Sign.negative, .zero, .positive] := by cases sign n <;> simp
  simp only [nilSigns, List.mem_filter, mem, true_and, Option.isNone_iff_eq_none, run,
    value, Option.map_eq_none_iff]
  rw [select_same m (representative (sign n))]

def nonnegativeSafe (m : Method) : Bool :=
  (run m 0).isSome && (run m 1).isSome

theorem nonnegative_iff (m : Method) :
    nonnegativeSafe m = true ↔ ∀ n, 0 ≤ n → run m n ≠ none := by
  simp only [nonnegativeSafe, Bool.and_eq_true, Option.isSome_iff_ne_none]
  constructor
  · rintro ⟨zero, pos⟩ n h
    by_cases z : n = 0
    · exact z ▸ zero
    · have same : sign n = sign 1 := by simp [sign, z, Int.not_lt.mpr h]
      unfold Ne at *
      rw [← nil_iff, same, nil_iff]
      exact pos
  · exact fun h => ⟨h 0 (by decide), h 1 (by decide)⟩

/-- Two adjacent points determine both integer coefficients on one
half-line. A nil branch is already identified by the first point. -/
private theorem two_points (a b : Branch) (n d : Int) (unit : d = 1 ∨ d = -1)
    (first : value a d = value b d) (second : value a (d+d) = value b (d+d)) :
    value a n = value b n := by
  cases a <;> cases b <;> simp [value] at *
  rename_i x y
  rw [Arithmetic.positional x, Arithmetic.positional y] at first second ⊢
  have equal : Arithmetic.eval x 0 none = Arithmetic.eval y 0 none ∧
      Arithmetic.eval x 1 (some 0) - Arithmetic.eval x 0 (some 0) =
      Arithmetic.eval y 1 (some 0) - Arithmetic.eval y 0 (some 0) := by
    rcases unit with rfl | rfl <;> omega
  rw [equal.1, equal.2]

def observations : List Int := [-1, -2, 0, 1, 2]

def Same (a b : Method) : Prop := ∀ n, run a n = run b n

theorem observations_iff (a b : Method) :
    (∀ n ∈ observations, run a n = run b n) ↔ Same a b := by
  refine ⟨fun h n => ?_, fun h n _ => h n⟩
  by_cases z : n = 0
  · exact z ▸ h 0 (by decide)
  have sample (q : Int) (same : sign n = sign q) (mem : q ∈ observations) :
      value (select a n) q = value (select b n) q := by
    rw [select_same a same, select_same b same]
    exact h q mem
  by_cases neg : n < 0
  · exact two_points _ _ n (-1) (by decide)
      (sample _ (by simp [sign, neg]) (by decide))
      (sample _ (by simp [sign, neg]) (by decide))
  · exact two_points _ _ n 1 (by decide)
      (sample _ (by simp [sign, neg, z]) (by decide))
      (sample _ (by simp [sign, neg, z]) (by decide))

def witness (a b : Method) : Option Int := observations.find? fun n => run a n != run b n

theorem witness_none_iff (a b : Method) : witness a b = none ↔ Same a b := by
  simp [witness, List.find?_eq_none, ← observations_iff]

theorem witness_valid {a b : Method} {n : Int} (h : witness a b = some n) :
    run a n ≠ run b n := by simpa using List.find?_some h

def integer : Reader.Domain := ⟨false, .integer⟩

def signature : Rbs.Method.Overload := ⟨integer, ⟨true, .integer⟩⟩

def output : Option Int → Reader.Return
  | none => .nilValue
  | some x => Arithmetic.integer x

theorem calls_iff (v : Reader.Return) :
    Rbs.Method.Calls [signature] v ↔ ∃ n, v = Arithmetic.integer n := by
  cases v with
  | nilValue => simp [Rbs.Method.Calls, signature, integer, Reader.Accepts, Arithmetic.integer]
  | scalar x =>
    cases x <;> simp [Rbs.Method.Calls, signature, integer, Reader.Accepts, Arithmetic.integer,
      ScalarExpr.Accepts, ScalarExpr.Value.kind]

theorem permitted (m : Method) (n : Int) :
    Rbs.Method.Yields [signature] (Arithmetic.integer n) (output (run m n)) := by
  refine ⟨signature, by simp, rfl, ?_⟩
  cases run m n <;> rfl

theorem consumer_iff (m : Method) :
    nonnegativeSafe m = true ↔ ∀ n, 0 ≤ n → Reader.Accepts integer (output (run m n)) := by
  rw [nonnegative_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  cases run m n <;> simp [output, integer, Arithmetic.integer, Reader.Accepts,
    ScalarExpr.Accepts, ScalarExpr.Value.kind]

end Rbs.Piecewise
