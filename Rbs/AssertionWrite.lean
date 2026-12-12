import Rbs.ArrayAlias

namespace Rbs.AssertionWrite
open Reader (Domain Return)

def integerArray : Domain := ⟨false, .integer⟩
def unionArray : Domain := ⟨false, .union .string .integer⟩
def originalElements : Tuple.Values := [.scalar (.integer 1)]
def addedElement : Return := .scalar (.string "tea")

private theorem original_integer : GenericArray.Fits integerArray originalElements := by
  simp [GenericArray.Fits, integerArray, originalElements, Reader.Accepts,
    ScalarExpr.Accepts, ScalarExpr.Value.kind]

private theorem original_union : GenericArray.Fits unionArray originalElements := by
  simp [GenericArray.Fits, unionArray, originalElements, Reader.Accepts,
    ScalarExpr.Accepts, ScalarExpr.Value.kind]

theorem accepts_append_with_assertion :
    GenericArray.Fits unionArray (ArrayAlias.original true originalElements addedElement) := by
  apply (ArrayAlias.original_iff true unionArray originalElements original_union addedElement).mpr
  intro _
  simp [unionArray, addedElement, Reader.Accepts, ScalarExpr.Accepts, ScalarExpr.Value.kind]

theorem rejects_append_without_assertion :
    ¬ GenericArray.Fits integerArray (ArrayAlias.original true originalElements addedElement) := by
  intro fits
  have accepts := (ArrayAlias.original_iff true integerArray originalElements original_integer addedElement).mp fits rfl
  simp [integerArray, addedElement, Reader.Accepts, ScalarExpr.Accepts, ScalarExpr.Value.kind] at accepts

end Rbs.AssertionWrite
