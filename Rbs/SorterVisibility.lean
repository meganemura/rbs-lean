import Std

/-!
The sorter's visibility pass fills each declaration from the current
marker unless an inline visibility is present. Attribute buckets erase
that value. Model the markers seen before an emitted attribute.
-/
namespace Rbs.SorterVisibility

inductive Access where
  | pub | priv
  deriving DecidableEq

open Access

def scan (current : Access) : List Access → Access
  | [] => current
  | v :: rest => scan v rest

def effective (markers : List Access) (declared : Option Access) : Access :=
  declared.getD (scan pub markers)

structure Context where
  singleton : Bool
  privateSingletonMethods : Bool
  publicInstanceMethods : Bool

/-- Singleton attributes precede the private singleton section.
Instance attributes follow the optional switch back to public. -/
def preceding (c : Context) : List Access :=
  if c.singleton then []
  else
    let prior := if c.privateSingletonMethods then [priv] else []
    if scan pub prior = priv && c.publicInstanceMethods then prior ++ [pub] else prior

/-- In the sampled RBS declarations a standalone marker affects instance
attributes. A singleton attribute uses its inline visibility or public. -/
def contract (singleton : Bool) (markers : List Access) (declared : Option Access) : Access :=
  if singleton then declared.getD pub else effective markers declared

def after (c : Context) : Access := contract c.singleton (preceding c) none

theorem private_iff (c : Context) :
    after c = priv ↔ c.singleton = false ∧ c.privateSingletonMethods = true ∧
      c.publicInstanceMethods = false := by
  rcases c with ⟨a, b, d⟩
  cases a <;> cases b <;> cases d <;> decide

/-- Each value is a method name with its associated type and owner.
Aliases in this observation inherit the target's effective visibility. -/
def observe (v : Access) (target : α) (aliases : List α) :=
  (target :: aliases).map fun item => (item, v)

theorem observe_iff (a b : Access) (target : α) (aliases : List α) :
    observe a target aliases = observe b target aliases ↔ a = b := by
  constructor
  · intro h
    exact (Prod.mk.inj (List.cons.inj h).1).2
  · rintro rfl
    rfl

theorem preserved_iff (c : Context) (markers : List Access) (declared : Option Access)
    (target : α) (aliases : List α) :
    observe (contract c.singleton markers declared) target aliases = observe (after c) target aliases ↔
      (contract c.singleton markers declared = priv ↔ c.singleton = false ∧
        c.privateSingletonMethods = true ∧ c.publicInstanceMethods = false) := by
  rw [observe_iff, ← private_iff]
  cases contract c.singleton markers declared <;> cases after c <;> decide

/-- Ordinary instance methods in the isolated control are emitted in
a section selected from their effective visibility. -/
def methodMarkers : Access → List Access
  | pub => []
  | priv => [priv]

theorem method_control (v : Access) (target : α) (aliases : List α) :
    observe (effective (methodMarkers v) none) target aliases = observe v target aliases := by
  cases v <;> rfl

end Rbs.SorterVisibility
