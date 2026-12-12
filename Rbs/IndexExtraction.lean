/-! List projection of a nonnegative index or half-open slice of
the observed ASCII string. The source probe independently checks
the literal and its local binding. -/
namespace Rbs.IndexExtraction

inductive Argument where
  | index (position : Nat)
  | range (first stop : Nat)
  deriving DecidableEq

def evaluate (text : List Char) : Argument → List Char
  | .index position => (text.drop position).take 1
  | .range first stop => (text.drop first).take (stop - first)

theorem same_argument (text : List Char) (old new : Argument) (preserved : old = new) :
    evaluate text old = evaluate text new := congrArg (evaluate text) preserved

theorem index_prefix (text : List Char) (start : Nat) :
    evaluate text (.index start) = evaluate text (.range start (start + 1)) := by
  simp [evaluate]

end Rbs.IndexExtraction
