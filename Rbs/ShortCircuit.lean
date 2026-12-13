/-! Evaluation of the right operand of `&&` and `||`.
A false left side of `&&`, and a true left side of `||`, skip the right
operand. Hoisting that operand runs it on the skipped path. A pure right
operand leaves the trace unchanged, so the hoist preserves the result. -/
namespace Rbs.ShortCircuit

inductive Op where
  | and
  | or
  deriving DecidableEq, Repr

inductive Operand where
  | effect
  | pure
  deriving DecidableEq, Repr

inductive Event where
  | key
  deriving DecidableEq, Repr

inductive Result where
  | stop (value : Bool)
  | cup
  deriving DecidableEq, Repr

abbrev Trace := List Event

def skips (op : Op) (flag : Bool) : Bool :=
  match op with
  | .and => !flag
  | .or => flag

def eval (operand : Operand) (state : Trace) : Trace :=
  match operand with
  | .pure => state
  | .effect => state ++ [.key]

def original (op : Op) (flag : Bool) (operand : Operand) (state : Trace) :
    Result × Trace :=
  if skips op flag then
    (.stop flag, state)
  else
    (.cup, eval operand state)

def hoisted (op : Op) (flag : Bool) (operand : Operand) (state : Trace) :
    Result × Trace :=
  let state := eval operand state
  if skips op flag then
    (.stop flag, state)
  else
    (.cup, state)

theorem and_false_skips (operand : Operand) (state : Trace) :
    original .and false operand state = (.stop false, state) := by
  simp [original, skips]

theorem and_false_hoisted (state : Trace) :
    hoisted .and false .effect state = (.stop false, state ++ [.key]) := by
  simp [hoisted, skips, eval]

theorem and_false_differs (state : Trace) :
    original .and false .effect state ≠ hoisted .and false .effect state := by
  intro same
  have := congrArg Prod.snd same
  simp [and_false_skips, and_false_hoisted] at this

theorem and_true_effect (state : Trace) :
    original .and true .effect state = hoisted .and true .effect state := by
  simp [original, hoisted, skips, eval]

theorem or_true_skips (operand : Operand) (state : Trace) :
    original .or true operand state = (.stop true, state) := by
  simp [original, skips]

theorem or_true_hoisted (state : Trace) :
    hoisted .or true .effect state = (.stop true, state ++ [.key]) := by
  simp [hoisted, skips, eval]

theorem or_true_differs (state : Trace) :
    original .or true .effect state ≠ hoisted .or true .effect state := by
  intro same
  have := congrArg Prod.snd same
  simp [or_true_skips, or_true_hoisted] at this

theorem or_false_effect (state : Trace) :
    original .or false .effect state = hoisted .or false .effect state := by
  simp [original, hoisted, skips, eval]

theorem pure_preserves (op : Op) (flag : Bool) (state : Trace) :
    original op flag .pure state = hoisted op flag .pure state := by
  cases op <;> cases flag <;> simp [original, hoisted, skips, eval]

theorem effect_not_preserved :
    ¬ (∀ state, original .and false .effect state = hoisted .and false .effect state) := by
  intro same
  exact and_false_differs [] (same [])

end Rbs.ShortCircuit
