import Rbs.SorterBuckets

/-!
A projection of the class tests in Sorter#sort_decl. Only the method
alias branch and the fallback are supported. A different first match
makes the projection fail, even if a later pattern would match too.
-/
namespace Rbs.SorterAliases

open SorterBuckets (Bag Events empty run pick)

inductive Kind where
  | classAlias | moduleAlias | instanceAlias | singletonAlias
  deriving DecidableEq

structure Entry where
  scope : List String
  kind : Kind
  name : String
  target : String
  deriving DecidableEq

structure Layout where
  patterns : List String
  chain : Kind → List String
  methodClass : String
  instanceKey : String
  singletonKey : String
  otherKey : String

def first (patterns chain : List String) : Option String :=
  patterns.find? fun pattern => chain.contains pattern

theorem first_iff (patterns chain : List String) (name : String) :
    first patterns chain = some name ↔
      name ∈ chain ∧ ∃ before after, patterns = before ++ name :: after ∧
        ∀ p ∈ before, p ∉ chain := by
  simp [first, List.find?_eq_some_iff_append]

theorem fallback_iff (patterns chain : List String) :
    first patterns chain = none ↔ ∀ p ∈ patterns, p ∉ chain := by
  simp [first, List.find?_eq_none]

def destination (l : Layout) (k : Kind) : String :=
  match k with
  | .instanceAlias => l.instanceKey
  | .singletonAlias => l.singletonKey
  | .classAlias | .moduleAlias => l.otherKey

def classify (l : Layout) (k : Kind) : Option String :=
  match first l.patterns (l.chain k) with
  | none => some l.otherKey
  | some who =>
    if who = l.methodClass then
      match k with
      | .instanceAlias => some l.instanceKey
      | .singletonAlias => some l.singletonKey
      | _ => none
    else none

def Checked (l : Layout) := ∀ k, classify l k = some (destination l k)

def classifyAll (l : Layout) (xs : List Entry) : Option (Events Entry) :=
  xs.mapM fun e => (classify l e.kind).map fun k => (k, e)

def execute (l : Layout) (initial : List String) (xs : List Entry) :=
  (classifyAll l xs).bind (run initial empty)

variable {l : Layout}

theorem classified (ok : Checked l) (xs : List Entry) :
    classifyAll l xs = some (xs.map fun e => (destination l e.kind, e)) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold classifyAll at *
    simp [List.mapM_cons, ok e.kind, ih]

theorem execute_iff (ok : Checked l) (initial : List String) (xs : List Entry) (out : Bag Entry) :
    execute l initial xs = some out ↔
      (∀ e ∈ xs, destination l e.kind ∈ initial) ∧
      ∀ key, out key = xs.filter (fun e => decide (destination l e.kind = key)) := by
  rw [execute, classified ok, Option.bind_some, SorterBuckets.run_iff]
  have filters (k : String) : xs.filterMap (fun e => if destination l e.kind = k then some e else none)
      = xs.filter (fun e => decide (destination l e.kind = k)) := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      by_cases h : destination l e.kind = k <;> simp [h, ih]
  simp [empty, pick, List.filterMap_map, Function.comp_def, filters]

theorem initialized (ok : Checked l) (initial : List String)
    (inst : l.instanceKey ∈ initial) (sing : l.singletonKey ∈ initial)
    (other : l.otherKey ∈ initial) (xs : List Entry) :
    ∃ out, execute l initial xs = some out := by
  refine ⟨_, (execute_iff ok ..).mpr ⟨?_, fun _ => rfl⟩⟩
  intro e _
  cases e.kind <;> simp [destination, inst, sing, other]

/-- The key of each method kind exists in the original layout. Under
this assumption the missing fallback matters precisely on a declaration
alias. The payload retains both the enclosing scope and the kind. -/
theorem without_fallback_iff (ok : Checked l) (initial : List String)
    (inst : l.instanceKey ∈ initial) (sing : l.singletonKey ∈ initial)
    (missing : l.otherKey ∉ initial) (xs : List Entry) :
    (∃ out, execute l initial xs = some out) ↔
      ∀ e ∈ xs, e.kind = .instanceAlias ∨ e.kind = .singletonAlias := by
  have kinds (e : Entry) : destination l e.kind ∈ initial ↔
      e.kind = .instanceAlias ∨ e.kind = .singletonAlias := by
    cases e.kind <;> simp [destination, inst, sing, missing]
  simp only [execute_iff ok, kinds]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · exact fun h => ⟨_, h, fun _ => rfl⟩

end Rbs.SorterAliases
