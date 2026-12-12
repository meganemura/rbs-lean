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

/-- Three independent edits restricted to attribute processing. -/
structure Edit where
  singletonDefault : Bool
  keepSingleton : Bool
  keepInstance : Bool
  deriving DecidableEq

def retain : Edit := ⟨false, true, true⟩
def corrected : Edit := ⟨true, true, true⟩

def annotate (edit : Edit) (singleton : Bool) (markers : List Access)
    (declared : Option Access) : Access :=
  declared.getD (if edit.singletonDefault && singleton then pub else scan pub markers)

def store (edit : Edit) (singleton : Bool) (value : Access) : Option Access :=
  if (if singleton then edit.keepSingleton else edit.keepInstance) then some value else none

def result (edit : Edit) (singleton : Bool) (markers : List Access)
    (declared : Option Access) (emitted : List Access) : Access :=
  contract singleton emitted (store edit singleton (annotate edit singleton markers declared))

def Compatible (edit : Edit) : Prop :=
  ∀ singleton markers declared emitted,
    result edit singleton markers declared emitted = contract singleton markers declared

/-- Retaining both temporary values is insufficient precisely on
unmodified singleton attributes after a private marker. -/
theorem retain_iff (singleton : Bool) (markers : List Access) (declared : Option Access)
    (emitted : List Access) :
    result retain singleton markers declared emitted = contract singleton markers declared ↔
      ¬ (singleton = true ∧ declared = none ∧ scan pub markers = priv) := by
  cases singleton <;> cases declared <;>
    simp [result, annotate, store, retain, contract, effective]
  cases scan pub markers <;> decide

theorem corrected_compatible : Compatible corrected := by
  intro singleton markers declared emitted
  cases singleton <;> rfl

/-- The three switches form a finite family of edits. These witnesses
force each switch independently of any enumeration of declarations. -/
theorem compatible_iff (edit : Edit) : Compatible edit ↔ edit = corrected := by
  constructor
  · intro ok
    have instanceCase := ok false [priv] none []
    have singletonCase := ok true [] (some priv) []
    have defaultCase := ok true [priv] none []
    rcases edit with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;>
      simp_all [result, annotate, store, contract, effective, scan, corrected]
  · rintro rfl
    exact corrected_compatible

theorem aliases_preserved (singleton : Bool) (markers : List Access) (declared : Option Access)
    (emitted : List Access) (target : α) (aliases : List α) :
    observe (result corrected singleton markers declared emitted) target aliases =
      observe (contract singleton markers declared) target aliases :=
  (observe_iff ..).mpr (corrected_compatible singleton markers declared emitted)

/-- Omit the inline modifier exactly when its absence gives the
desired visibility at this output position. -/
def minimal (singleton : Bool) (emitted : List Access) (desired : Access) :=
  if contract singleton emitted none = desired then none else some desired

theorem omit_iff (singleton : Bool) (emitted : List Access) (desired : Access) :
    contract singleton emitted none = desired ↔
      (if singleton then pub else scan pub emitted) = desired := by
  cases singleton <;> rfl

theorem modifier_iff (singleton : Bool) (emitted : List Access)
    (desired : Access) (modifier : Option Access) :
    contract singleton emitted modifier = desired ↔
      modifier = some desired ∨ (modifier = none ∧ minimal singleton emitted desired = none) := by
  cases modifier with
  | none => simp [minimal]
  | some v => cases singleton <;> simp [contract, effective]

/-- Correctness plus omitting every redundant modifier determines the
policy uniquely. This minimizes the presence of a modifier at one site. -/
theorem minimal_iff (singleton : Bool) (emitted : List Access)
    (desired : Access) (modifier : Option Access) :
    (contract singleton emitted modifier = desired ∧
      (contract singleton emitted none = desired → modifier = none)) ↔
      modifier = minimal singleton emitted desired := by
  rw [modifier_iff]
  unfold minimal
  split <;> simp_all

theorem minimal_preserves (singleton : Bool) (emitted : List Access) (desired : Access) :
    contract singleton emitted (minimal singleton emitted desired) = desired :=
  ((minimal_iff ..).mpr rfl).1

theorem minimal_aliases (singleton : Bool) (markers emitted : List Access)
    (declared : Option Access) (target : α) (aliases : List α) :
    observe (contract singleton emitted
      (minimal singleton emitted (annotate corrected singleton markers declared))) target aliases =
      observe (contract singleton markers declared) target aliases := by
  rw [observe_iff, minimal_preserves]
  cases singleton <;> rfl

end Rbs.SorterVisibility
