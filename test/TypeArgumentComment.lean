import Rbs.TypeArgumentComment

open Rbs.TypeArgumentComment

example : commentText ≠ reportedType :=
  comment_ne_reported

example : judge commentText reportedType rubyResult commentText commentText rubyResult = .reported :=
  comment_stored_as_return

example : judge commentText reportedType rubyResult reportedType reportedType rubyResult = .comment :=
  return_stored_as_comment

example : judge commentText reportedType rubyResult commentText reportedType rubyResult = .kept :=
  measured_kept
