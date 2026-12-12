import Rbs.CallShape

/-!
Integer arithmetic for one required amount and an optional, nullable
keyword. Ruby zero is truthy. Only nil uses the literal fallback.
No dispatch, effects or exceptions in this model.
-/
namespace Rbs.Arithmetic

inductive Expr where
  | amount
  | literal (value : Int)
  | keywordOr (fallback : Int)
  | add (left right : Expr)
  deriving DecidableEq

structure Method where
  defaultValue : Option Int
  body : Expr

structure Input where
  amount : Int
  keyword : Option (Option Int) -- omitted, explicit nil, or supplied integer
  deriving DecidableEq

def eval : Expr → Int → Option Int → Int
  | .amount, n, _ => n
  | .literal v, _, _ => v
  | .keywordOr k, _, tax => tax.getD k
  | .add a b, n, tax => eval a n tax + eval b n tax

def run (m : Method) (i : Input) : Int :=
  eval m.body i.amount (i.keyword.getD m.defaultValue)

/-- The coefficient of the positional parameter is independent of
the keyword, including when the caller omits it or supplies nil. -/
theorem positional (e : Expr) (n : Int) (tax : Option Int) :
    eval e n tax = eval e 0 tax + (eval e 1 (some 0) - eval e 0 (some 0)) * n := by
  induction e with
  | amount | literal | keywordOr => simp [eval]
  | add a b ha hb =>
    simp only [eval, Int.sub_mul, Int.add_mul] at *
    omega

/-- With an explicit integer, the remaining coefficient and intercept
are determined by the cases 0 and 1. -/
theorem keyword (e : Expr) (tax : Int) :
    eval e 0 (some tax) = eval e 0 (some 0) + (eval e 0 (some 1) - eval e 0 (some 0)) * tax := by
  induction e with
  | amount | literal | keywordOr => simp [eval]
  | add a b ha hb =>
    simp only [eval, Int.sub_mul, Int.add_mul] at *
    omega

def observations : List Input :=
  [⟨0, none⟩, ⟨0, some none⟩, ⟨0, some (some 0)⟩,
   ⟨1, some (some 0)⟩, ⟨0, some (some 1)⟩]

def Same (a b : Method) : Prop := ∀ i, run a i = run b i

theorem observations_iff (a b : Method) :
    (∀ i ∈ observations, run a i = run b i) ↔ Same a b := by
  refine ⟨fun h => ?_, fun h i _ => h i⟩
  have z : eval a.body 0 (some 0) = eval b.body 0 (some 0) :=
    h ⟨0, some (some 0)⟩ (by decide)
  have x : eval a.body 1 (some 0) = eval b.body 1 (some 0) :=
    h ⟨1, some (some 0)⟩ (by decide)
  have y : eval a.body 0 (some 1) = eval b.body 0 (some 1) :=
    h ⟨0, some (some 1)⟩ (by decide)
  rintro ⟨n, arg⟩
  have intercept : eval a.body 0 (arg.getD a.defaultValue) =
      eval b.body 0 (arg.getD b.defaultValue) := by
    match arg with
    | none => exact h ⟨0, none⟩ (by decide)
    | some none => exact h ⟨0, some none⟩ (by decide)
    | some (some t) =>
      change eval a.body 0 (some t) = eval b.body 0 (some t)
      rw [keyword a.body t, keyword b.body t, z, y]
  change eval a.body n (arg.getD a.defaultValue) = eval b.body n (arg.getD b.defaultValue)
  rw [positional a.body, positional b.body n, intercept, z, x]

/-- Each of these five probes can be the only distinguishing probe
in this specific set. No claim about arbitrary other probe sets. -/
theorem irredundant (i : Input) (member : i ∈ observations) :
    ∃ a b, observations.filter (fun j => run a j != run b j) = [i] := by
  simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨none, .keywordOr 0⟩, ⟨some 1, .keywordOr 0⟩, by decide⟩
  · exact ⟨⟨some 0, .keywordOr 1⟩, ⟨some 0, .keywordOr 0⟩, by decide⟩
  · exact ⟨⟨none, .add .amount (.keywordOr 1)⟩, ⟨none, .literal 1⟩, by decide⟩
  · exact ⟨⟨none, .amount⟩, ⟨none, .literal 0⟩, by decide⟩
  · exact ⟨⟨none, .keywordOr 0⟩, ⟨none, .literal 0⟩, by decide⟩

def witness (a b : Method) : Option Input :=
  observations.find? fun i => run a i != run b i

theorem witness_none_iff (a b : Method) : witness a b = none ↔ Same a b := by
  simp [witness, List.find?_eq_none, ← observations_iff]

theorem witness_valid {a b : Method} {i : Input} (h : witness a b = some i) :
    run a i ≠ run b i := by
  simpa using List.find?_some h

def contract (label : String) : CallShape.Contract :=
  ⟨⟨true, false, .integer⟩, label, ⟨false, true, .integer⟩, ⟨false, .integer⟩⟩

def integer (n : Int) : Reader.Return := .scalar (.integer n)

def call (label : String) (i : Input) : Binding.Call :=
  ⟨some (integer i.amount), i.keyword.map fun v => (label, (v.map integer).getD .nilValue)⟩

theorem admitted (label : String) (i : Input) :
    CallShape.Calls (contract label) (call label i) := by
  obtain ⟨n, _ | (_ | k)⟩ := i <;>
    simp [contract, call, integer, CallShape.Calls, CallShape.row, Reader.Return.row,
      Row.present, Accepts, ScalarExpr.Accepts, ScalarExpr.Value.kind]

private theorem required_integer {v : Option Reader.Return}
    (h : Accepts ⟨true, false, .integer⟩ (CallShape.row v)) : ∃ n, v = some (integer n) := by
  match v with
  | some (.scalar (.integer n)) => exact ⟨n, rfl⟩
  | none | some .nilValue | some (.scalar (.string _)) => contradiction

theorem calls_iff (label : String) (c : Binding.Call) :
    CallShape.Calls (contract label) c ↔ ∃ i, c = call label i := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨p, k⟩ := c
    obtain ⟨hp, hk, hl⟩ := h
    obtain ⟨n, eq⟩ := required_integer hp
    change p = _ at eq
    subst p
    match k with
    | none => exact ⟨⟨n, none⟩, rfl⟩
    | some (key, v) =>
      have eq : key = label := hl key v rfl
      subst key
      cases v with
      | nilValue => exact ⟨⟨n, some none⟩, rfl⟩
      | scalar value =>
        cases value with
        | integer t => exact ⟨⟨n, some (some t)⟩, rfl⟩
        | string _ => contradiction
  · rintro ⟨i, rfl⟩
    exact admitted _ _

theorem call_injective (label : String) (i j : Input) :
    call label i = call label j → i = j := by
  obtain ⟨n, _ | (_ | k)⟩ := i <;> obtain ⟨m, _ | (_ | v)⟩ := j <;>
    simp [call, integer]

/-- Exactly the calls admitted by the declared signature have the
same result under both computations when the checker reports no witness. -/
theorem agreement_iff (label : String) (a b : Method) :
    witness a b = none ↔
      ∀ c, CallShape.Calls (contract label) c →
        ∃ i, c = call label i ∧ run a i = run b i := by
  rw [witness_none_iff]
  constructor
  · intro h c hc
    obtain ⟨i, eq⟩ := (calls_iff ..).mp hc
    exact ⟨i, eq, h i⟩
  · intro h i
    obtain ⟨j, eq, same⟩ := h _ (admitted label i)
    rw [call_injective _ _ _ eq]
    exact same

end Rbs.Arithmetic
