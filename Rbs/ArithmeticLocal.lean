import Rbs.Arithmetic

/-!
A single fresh local. Its initializer has no local reads. The body can
read the saved value any number of times, but no inputs can be changed.
-/
namespace Rbs.Arithmetic

inductive OpenExpr where
  | plain (term : Expr)
  | read
  | add (left right : OpenExpr)
  deriving DecidableEq

structure LocalMethod where
  defaultValue : Option Int
  init : Expr
  body : OpenExpr

def evalOpen (n : Int) (tax : Option Int) (saved : Int) : OpenExpr → Int
  | .plain e => eval e n tax
  | .read => saved
  | .add a b => evalOpen n tax saved a + evalOpen n tax saved b

def runLocal (m : LocalMethod) (i : Input) : Int :=
  let tax := i.keyword.getD m.defaultValue
  let saved := eval m.init i.amount tax
  evalOpen i.amount tax saved m.body

def substitute (init : Expr) : OpenExpr → Expr
  | .plain e => e
  | .read => init
  | .add a b => .add (substitute init a) (substitute init b)

theorem substitute_correct (init : Expr) (body : OpenExpr) (n : Int) (tax : Option Int) :
    eval (substitute init body) n tax = evalOpen n tax (eval init n tax) body := by
  induction body with
  | plain | read => rfl
  | add a b ha hb => simp only [substitute, eval, evalOpen, ha, hb]

def inlineLocal (m : LocalMethod) : Method :=
  ⟨m.defaultValue, substitute m.init m.body⟩

theorem inlineLocal_correct (m : LocalMethod) (i : Input) :
    run (inlineLocal m) i = runLocal m i :=
  substitute_correct ..

theorem extract_iff (a : Method) (b : LocalMethod) :
    witness a (inlineLocal b) = none ↔ ∀ i, run a i = runLocal b i := by
  simp only [witness_none_iff, Same, inlineLocal_correct]

theorem inline_iff (a : LocalMethod) (b : Method) :
    witness (inlineLocal a) b = none ↔ ∀ i, runLocal a i = run b i := by
  simp only [witness_none_iff, Same, inlineLocal_correct]

theorem locals_iff (a b : LocalMethod) :
    witness (inlineLocal a) (inlineLocal b) = none ↔ ∀ i, runLocal a i = runLocal b i := by
  simp only [witness_none_iff, Same, inlineLocal_correct]

theorem extract_witness {a : Method} {b : LocalMethod} {i : Input}
    (h : witness a (inlineLocal b) = some i) : run a i ≠ runLocal b i := by
  simpa only [inlineLocal_correct] using witness_valid h

end Rbs.Arithmetic
