import Rbs.TypeBounds

/-!
First-child/next-sibling encoding of a forest of type expressions.
A named reference has a site. Other nodes can have children as well.
The projection of the RBS syntax and the independent required sites
are supplied by the caller.
-/
namespace Rbs.BoundTree

inductive Forest (α : Type) where
  | done
  | node (site : Option α) (children siblings : Forest α)

variable {α : Type}

def walk : Forest α → List α
  | .done => []
  | .node s children rest => s.toList ++ walk children ++ walk rest

variable [DecidableEq α]

def multiplicity (key : α) : Forest α → Nat
  | .done => 0
  | .node s children rest =>
      (if s = some key then 1 else 0) + multiplicity key children + multiplicity key rest

theorem count_walk (f : Forest α) (key : α) :
    (walk f).count key = multiplicity key f := by
  induction f with
  | done => rfl
  | node s children rest hc hr =>
    rw [walk, multiplicity, List.count_append, List.count_append, hc, hr]
    cases s <;> simp [List.count_cons]

/-- Compare complete occurrences independent of traversal order. -/
def exactSites (f : Forest α) (required : List α) : Bool :=
  decide ((walk f).Perm required)

theorem exactSites_iff (f : Forest α) (required : List α) :
    exactSites f required = true ↔
      ∀ key, multiplicity key f = required.count key := by
  simp only [exactSites, decide_eq_true_eq, List.perm_iff_count, count_walk]

theorem sufficient (f : Forest α) (required : List α) (ok : exactSites f required = true)
    {β : Type} [DecidableEq β] (path : α → β) (known : List β) :
    TypeBounds.present known ((walk f).map path) = TypeBounds.present known (required.map path) := by
  have perm := (of_decide_eq_true ok).map path
  apply Bool.eq_iff_iff.mpr
  simp only [TypeBounds.present_iff, perm.mem_iff]

end Rbs.BoundTree
