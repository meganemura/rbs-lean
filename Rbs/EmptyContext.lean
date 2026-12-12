import Rbs.GenericArray

namespace Rbs.EmptyContext
open Reader (Domain Return)

theorem empty_fits (domain : Domain) : GenericArray.Fits domain [] := by
  simp [GenericArray.Fits]

def strings : Domain := ⟨false, .string⟩
def integers : Domain := ⟨false, .integer⟩
def sample : Tuple.Values := [.scalar (.string "tea")]

theorem same_empty_observation :
    GenericArray.Fits strings [] ∧ GenericArray.Fits integers [] :=
  ⟨empty_fits strings, empty_fits integers⟩

theorem distinct_write_domains :
    GenericArray.Fits strings sample ∧ ¬ GenericArray.Fits integers sample := by
  simp [GenericArray.Fits, strings, integers, sample, Reader.Accepts,
    ScalarExpr.Accepts, ScalarExpr.Value.kind]

end Rbs.EmptyContext
