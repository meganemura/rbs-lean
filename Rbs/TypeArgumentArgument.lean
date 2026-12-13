/-! Scarp's argument type is the role parameter, not the explicit type
argument written in the comment. Storing the comment as that argument
type keeps the role value and the return type and loses the measurement. -/
namespace Rbs.TypeArgumentArgument

inductive Verdict where
  | kept
  | role
  | returned
  | comment
  | argument
  deriving DecidableEq, Repr

/-- `comment` is the text after `# $`. `argumentType` is the type Scarp
prints for the role argument. `returnType` is the return Scarp prints.
`role` is the Ruby value of that argument. -/
def judge (comment argumentType returnType role gotComment gotArgument gotReturn gotRole : String) :
    Verdict :=
  if role != gotRole then
    .role
  else if returnType != gotReturn then
    .returned
  else if comment != gotComment then
    .comment
  else if argumentType != gotArgument then
    .argument
  else
    .kept

theorem stored_comment_as_argument (comment argumentType returnType role : String)
    (diff : (argumentType != comment) = true) :
    judge comment argumentType returnType role comment comment returnType role = .argument := by
  simp [judge, diff]

theorem stored_argument_as_comment (comment argumentType returnType role : String)
    (diff : (comment != argumentType) = true) :
    judge comment argumentType returnType role argumentType argumentType returnType role = .comment := by
  simp [judge, diff]

def commentText : String := "String"

def argumentType : String := "::Symbol"

def returnType : String := "::Symbol"

def roleValue : String := "same"

theorem comment_ne_argument : commentText ≠ argumentType := by
  decide

theorem comment_stored_as_argument :
    judge commentText argumentType returnType roleValue commentText commentText returnType roleValue =
      .argument := by
  decide

theorem argument_stored_as_comment :
    judge commentText argumentType returnType roleValue argumentType argumentType returnType roleValue =
      .comment := by
  decide

theorem measured_kept :
    judge commentText argumentType returnType roleValue commentText argumentType returnType roleValue =
      .kept := by
  decide

end Rbs.TypeArgumentArgument
