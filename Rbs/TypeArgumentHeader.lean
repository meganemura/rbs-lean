import Rbs.TypeArgumentGuard

/-! A declaration header can skip a whole subtree or remove one line
from its comment map. The declaration body keeps its own map. -/
namespace Rbs.TypeArgumentHeader
open TypeArgumentOwner

structure Scope where
  path : List Nat
  line : Option Nat

def inScope (scope : Scope) (site : Selector) :=
  (scope.path == site.path) || above scope.path site.path

def masks (scope : Scope) (site : Selector) :=
  inScope scope site && (scope.line.isNone || scope.line == some site.line)

def eligible (scopes : List Scope) (sites : List Selector) :=
  sites.filter fun site => !(scopes.any fun s => masks s site)

theorem eligible_iff (scopes : List Scope) (sites : List Selector) (site : Selector) :
    site ∈ eligible scopes sites ↔
      site ∈ sites ∧ ∀ s ∈ scopes, masks s site = false := by
  simp [eligible, List.any_eq_false, Bool.not_true]

theorem whole_header (scope : Scope) (scopes : List Scope) (sites : List Selector) (site : Selector)
    (member : scope ∈ scopes) (inside : inScope scope site = true) (full : scope.line = none) :
    site ∉ eligible scopes sites := by
  intro survived
  have unmasked := ((eligible_iff ..).mp survived).2 scope member
  simp [masks, inside, full] at unmasked

theorem other_line (path : List Nat) (line : Nat) (sites : List Selector) (site : Selector)
    (member : site ∈ sites) (different : site.line ≠ line) :
    site ∈ eligible [⟨path, some line⟩] sites := by
  apply (eligible_iff ..).mpr
  simpa [masks, Ne.symm different] using member

/-- Given the projected scopes, either restriction can be applied first. -/
theorem commute (scopes : List Scope) (factories : List TypeArgumentGuard.Factory)
    (sites : List Selector) :
    eligible scopes (TypeArgumentGuard.eligible factories sites) =
      TypeArgumentGuard.eligible factories (eligible scopes sites) := by
  simp [eligible, TypeArgumentGuard.eligible, List.filter_filter, Bool.and_comm]

end Rbs.TypeArgumentHeader
