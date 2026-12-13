/-! The text of an explicit type argument comment is not the return
type Scarp prints. Storing one in place of the other keeps the Ruby
result and loses the measurement. -/
namespace Rbs.TypeArgumentComment

inductive Verdict where
  | kept
  | comment
  | reported
  | result
  deriving DecidableEq, Repr

/-- `comment` is the text written after `# $`. `reported` is the return
type Scarp prints. `result` is the Ruby value. -/
def judge (comment reported result gotComment gotReported gotResult : String) : Verdict :=
  if result != gotResult then
    .result
  else if comment != gotComment then
    .comment
  else if reported != gotReported then
    .reported
  else
    .kept

theorem stored_comment_as_return (comment reported result : String)
    (diff : (reported != comment) = true) :
    judge comment reported result comment comment result = .reported := by
  simp [judge, diff]

theorem stored_return_as_comment (comment reported result : String)
    (diff : (comment != reported) = true) :
    judge comment reported result reported reported result = .comment := by
  simp [judge, diff]

def commentText : String := "String"

def reportedType : String := "::Symbol"

def rubyResult : String := "same"

theorem comment_ne_reported : commentText ≠ reportedType := by
  decide

theorem comment_stored_as_return :
    judge commentText reportedType rubyResult commentText commentText rubyResult = .reported := by
  decide

theorem return_stored_as_comment :
    judge commentText reportedType rubyResult reportedType reportedType rubyResult = .comment := by
  decide

theorem measured_kept :
    judge commentText reportedType rubyResult commentText reportedType rubyResult = .kept := by
  decide

end Rbs.TypeArgumentComment
