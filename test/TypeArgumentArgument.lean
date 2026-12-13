import Rbs.TypeArgumentArgument

open Rbs.TypeArgumentArgument

example : commentText ≠ argumentType :=
  comment_ne_argument

example :
    judge commentText argumentType returnType roleValue commentText commentText returnType roleValue =
      .argument :=
  comment_stored_as_argument

example :
    judge commentText argumentType returnType roleValue argumentType argumentType returnType roleValue =
      .comment :=
  argument_stored_as_comment

example :
    judge commentText argumentType returnType roleValue commentText argumentType returnType roleValue =
      .kept :=
  measured_kept
