import Rbs.EditTransport

/-! Direct constant location queries with inheritance disabled.
The source inventory supplies the canonical owner and the token of every
possible definition. Multiple definitions leave the selection unresolved. -/
namespace Rbs.ConstantLocation

open Rbs.EditTransport

structure Query where
  owner : String
  name : String
  deriving DecidableEq

structure Declaration where
  key : Query
  file : String
  offset : Nat
  width : Nat
  deriving DecidableEq

inductive Selection where
  | missing
  | ambiguous
  | found (site : Declaration)
  deriving DecidableEq

def direct (inventory : List Declaration) (query : Query) : Selection :=
  match inventory.filter (fun entry => decide (entry.key = query)) with
  | [] => .missing
  | [entry] => .found entry
  | _ => .ambiguous

def observe (inventory : List Declaration) (query : Query) (files : String → List UInt8) :
    Option (String × Nat) :=
  match direct inventory query with
  | .found site => some (site.file, sourceLine (files site.file) site.offset)
  | _ => none

theorem direct_ignores_unrelated (inventory additional : List Declaration) (query : Query)
    (unrelated : ∀ entry ∈ additional, entry.key ≠ query) :
    direct (inventory ++ additional) query = direct inventory query := by
  have absent : additional.filter (fun entry => decide (entry.key = query)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry contained
    simp [unrelated entry contained]
  simp [direct, List.filter_append, absent]

/-- A direct lookup keeps both observed components when the uniquely
    selected source token stays in its file and keeps its line. -/
theorem direct_transport_preserves_location
    (oldInventory newInventory : List Declaration) (query : Query)
    (oldFiles newFiles : String → List UInt8) (edit : Replacement) (old new : Declaration)
    (oldSelected : direct oldInventory query = .found old)
    (newSelected : direct newInventory query = .found new)
    (sameFile : old.file = new.file)
    (oldBytes : oldFiles old.file = before edit)
    (newBytes : newFiles new.file = after edit)
    (transported : transport edit old.offset old.width = some new.offset)
    (stable : old.offset + old.width ≤ edit.keptBefore.length ∨
      newlineCount edit.inserted = newlineCount edit.removed) :
    observe oldInventory query oldFiles = observe newInventory query newFiles := by
  have delta := sourceLine_transport_delta edit old.offset old.width new.offset transported
  have equal : sourceLine (after edit) new.offset = sourceLine (before edit) old.offset := by
    rcases stable with fits | balanced
    · simpa [fits] using delta
    · exact transport_preserves_source_line edit old.offset old.width new.offset transported balanced
  simp only [observe, oldSelected, newSelected, oldBytes, newBytes]
  rw [sameFile, equal]

/-- One class in a receiver's superclass chain with its directly prepended
    and included modules. -/
structure ClassLayout where
  name : String
  prepends : List String
  includes : List String
  deriving DecidableEq

/-- Inherited constant lookup along an explicit owner order. -/
def inherited (inventory : List Declaration) : List String → String → Selection
  | [], _ => .missing
  | owner :: rest, name =>
      match direct inventory ⟨owner, name⟩ with
      | .missing => inherited inventory rest name
      | other => other

/-- Owner order searched by CRuby `const_get`: the receiver itself first,
    then its mixins, and for each superclass its prepended modules before
    the superclass itself and its included modules. -/
def constGetOrder : List ClassLayout → List String
  | [] => []
  | receiver :: ancestors =>
      receiver.name :: receiver.prepends ++ receiver.includes ++
        ancestors.flatMap (fun p => p.prepends ++ p.name :: p.includes)

/-- Owner order searched by CRuby `const_source_location`: each class in
    the superclass chain is checked before its own prepended and included
    modules. -/
def sourceLocationOrder (chain : List ClassLayout) : List String :=
  chain.flatMap (fun k => k.name :: k.prepends ++ k.includes)

def observeInherited (inventory : List Declaration) (order : List String) (name : String)
    (files : String → List UInt8) : Option (String × Nat) :=
  match inherited inventory order name with
  | .found site => some (site.file, sourceLine (files site.file) site.offset)
  | _ => none

theorem inherited_head_found (inventory : List Declaration) (owner : String)
    (rest : List String) (name : String) (site : Declaration)
    (found : direct inventory ⟨owner, name⟩ = .found site) :
    inherited inventory (owner :: rest) name = .found site := by
  simp [inherited, found]

theorem inherited_skip_missing (inventory : List Declaration) (owner : String)
    (rest : List String) (name : String)
    (absent : direct inventory ⟨owner, name⟩ = .missing) :
    inherited inventory (owner :: rest) name = inherited inventory rest name := by
  simp [inherited, absent]

/-- Without prepended modules on any superclass, `const_get` and
    `const_source_location` search the exact same owner order. -/
theorem no_ancestor_prepends_orders_agree (receiver : ClassLayout) (ancestors : List ClassLayout)
    (noPrepend : ∀ p ∈ ancestors, p.prepends = []) :
    constGetOrder (receiver :: ancestors) = sourceLocationOrder (receiver :: ancestors) := by
  have flatEq :
      ancestors.flatMap (fun p => p.prepends ++ p.name :: p.includes) =
      ancestors.flatMap (fun p => p.name :: p.prepends ++ p.includes) := by
    induction ancestors with
    | nil => rfl
    | cons p ps ih =>
        have hp : p.prepends = [] := noPrepend p (by simp)
        have hps : ∀ q ∈ ps, q.prepends = [] := fun q hq => noPrepend q (by simp [hq])
        simp [List.flatMap_cons, hp, ih hps]
  simp [constGetOrder, sourceLocationOrder, List.flatMap_cons, flatEq]

/-- When a module is prepended to an ancestor and both the module and the
    ancestor define the constant, `const_get` selects the prepended module
    while `const_source_location` selects the ancestor, so the two lookup
    orders cannot be conflated. -/
theorem ancestor_prepend_diverges (inventory : List Declaration)
    (child parent mixin name : String) (mixinSite parentSite : Declaration)
    (childMissing : direct inventory ⟨child, name⟩ = .missing)
    (mixinFound : direct inventory ⟨mixin, name⟩ = .found mixinSite)
    (parentFound : direct inventory ⟨parent, name⟩ = .found parentSite)
    (distinct : mixinSite ≠ parentSite) :
    inherited inventory (constGetOrder [⟨child, [], []⟩, ⟨parent, [mixin], []⟩]) name = .found mixinSite ∧
    inherited inventory (sourceLocationOrder [⟨child, [], []⟩, ⟨parent, [mixin], []⟩]) name = .found parentSite ∧
    inherited inventory (constGetOrder [⟨child, [], []⟩, ⟨parent, [mixin], []⟩]) name ≠
      inherited inventory (sourceLocationOrder [⟨child, [], []⟩, ⟨parent, [mixin], []⟩]) name := by
  refine ⟨?_, ?_, ?_⟩
  · simp [constGetOrder, inherited, childMissing, mixinFound]
  · simp [sourceLocationOrder, inherited, childMissing, parentFound]
  · simp [constGetOrder, sourceLocationOrder, inherited, childMissing, mixinFound, parentFound, distinct]

/-- When a module is included on the receiver and no ancestor has prepends,
    both `const_get` and `const_source_location` select the included module. -/
theorem receiver_include_agrees (inventory : List Declaration)
    (receiver parent mixin name : String) (mixinSite : Declaration)
    (receiverMissing : direct inventory ⟨receiver, name⟩ = .missing)
    (mixinFound : direct inventory ⟨mixin, name⟩ = .found mixinSite) :
    inherited inventory (constGetOrder [⟨receiver, [], [mixin]⟩, ⟨parent, [], []⟩]) name = .found mixinSite ∧
    inherited inventory (sourceLocationOrder [⟨receiver, [], [mixin]⟩, ⟨parent, [], []⟩]) name = .found mixinSite := by
  constructor
  · simp [constGetOrder, inherited, receiverMissing, mixinFound]
  · simp [sourceLocationOrder, inherited, receiverMissing, mixinFound]

end Rbs.ConstantLocation
