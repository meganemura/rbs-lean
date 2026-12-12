/-! Projection of outer selection for the observed two-call array chain.
An unknown inner element can flow to an explicitly chosen outer type
while the inner observation remains unknown. -/
namespace Rbs.NestedContext

inductive KnownElement where
  | string
  | integer
  deriving DecidableEq

inductive Element where
  | unknown
  | known (element : KnownElement)
  deriving DecidableEq

def selectOuter (explicit : Option KnownElement) (inner : Element) : Option Element :=
  match explicit with
  | none => some inner
  | some e => if inner = .unknown ∨ inner = .known e then some (.known e) else none

theorem inferred_outer (inner : Element) : selectOuter none inner = some inner := rfl

theorem unknown_inner (explicit : KnownElement) :
    selectOuter (some explicit) .unknown = some (.known explicit) := by
  simp [selectOuter]

theorem conflict_iff (explicit : KnownElement) (inner : Element) :
    selectOuter (some explicit) inner = none ↔ inner ≠ .unknown ∧ inner ≠ .known explicit := by
  simp [selectOuter, ite_eq_right_iff]

theorem same_inner (explicit : KnownElement) :
    selectOuter (some explicit) (.known explicit) = some (.known explicit) := by
  simp [selectOuter]

end Rbs.NestedContext
