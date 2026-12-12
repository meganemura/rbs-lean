import Rbs.TypeArgumentOwner

/-! A factory call may mask an explicit type argument in its own
argument subtree. The interval comes from the send expression, which
excludes a Ruby block passed to the call. -/
namespace Rbs.TypeArgumentGuard
open TypeArgumentOwner

structure Factory where
  path : List Nat
  first : Nat
  last : Nat

def interior (f : Factory) (line : Nat) : Bool :=
  decide (f.first < line ∧ line < f.last)

def masks (f : Factory) (site : Selector) :=
  above f.path site.path && interior f site.line

def eligible (factories : List Factory) (sites : List Selector) :=
  sites.filter fun site => !(factories.any fun f => masks f site)

def guardedOwners (line : Nat) (factories : List Factory) (sites : List Selector) :=
  owners line (eligible factories sites)

theorem eligible_iff (factories : List Factory) (sites : List Selector) (site : Selector) :
    site ∈ eligible factories sites ↔
      site ∈ sites ∧ ∀ f ∈ factories, masks f site = false := by
  simp [eligible, List.any_eq_false, Bool.not_true]

theorem hidden_interior (line : Nat) (factories : List Factory) (sites : List Selector)
    (f : Factory) (site : Selector) (hf : f ∈ factories)
    (below : above f.path site.path = true)
    (hfirst : f.first < site.line) (hlast : site.line < f.last) :
    site ∉ guardedOwners line factories sites := by
  intro accepted
  have candidate := ((owns_iff ..).mp accepted).1
  have survives := ((eligible_iff ..).mp candidate).2 f hf
  simp [masks, interior, below, hfirst, hlast] at survives

theorem boundary_eligible (f : Factory) (sites : List Selector) (site : Selector)
    (present : site ∈ sites) (h : site.line ≤ f.first ∨ f.last ≤ site.line) :
    site ∈ eligible [f] sites := by
  apply (eligible_iff ..).mpr
  refine ⟨present, ?_⟩
  intro other mem
  have eq : other = f := by simpa using mem
  subst other
  have outside : ¬(f.first < site.line ∧ site.line < f.last) := by omega
  simp [masks, interior, outside]

/-- The mask is a condition on projected descendants and does not
    remove an independent candidate on the same line. -/
theorem independent_eligible (f : Factory) (sites : List Selector) (site : Selector)
    (present : site ∈ sites) (independent : above f.path site.path = false) :
    site ∈ eligible [f] sites := by
  apply (eligible_iff ..).mpr
  refine ⟨present, ?_⟩
  intro other mem
  have eq : other = f := by simpa using mem
  subst other
  simp [masks, independent]

end Rbs.TypeArgumentGuard
