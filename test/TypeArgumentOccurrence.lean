import Rbs.TypeArgumentOccurrence

open Rbs.TypeArgumentOccurrence

example (comment : String) : pick.arguments.map (subst "T" comment) = pick.arguments :=
  arguments_ignore_comment comment

example (comment : String) : subst "T" comment pick.returnType = pick.returnType :=
  return_ignores_comment comment

example (left right : String) :
    pick.arguments.map (subst "T" left) = pick.arguments.map (subst "T" right) :=
  exchange_keeps_arguments left right

example (left right : String) :
    subst "T" left pick.returnType = subst "T" right pick.returnType :=
  exchange_keeps_return left right

example : judge argumentType returnType roleValue "String" returnType roleValue = .argument :=
  changed_argument

example : judge argumentType returnType roleValue argumentType "String" roleValue = .returned :=
  changed_return
