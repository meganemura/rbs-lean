import Rbs.TypeArgumentInstantiation

open Rbs.TypeArgumentInstantiation

example (comment : String) :
    Rbs.TypeArgumentOccurrence.subst "T" comment returnsParam.returnType =
      .const comment :=
  return_follows_comment comment

example (comment : String) :
    returnsParam.arguments.map (Rbs.TypeArgumentOccurrence.subst "T" comment) =
      returnsParam.arguments :=
  argument_ignores_comment comment

example (left right : String) (diff : left ≠ right) :
    Rbs.TypeArgumentOccurrence.subst "T" left returnsParam.returnType ≠
      Rbs.TypeArgumentOccurrence.subst "T" right returnsParam.returnType :=
  comments_split_return left right diff

example : judge stringReturn roleValue symbolReturn roleValue = .returned :=
  string_not_symbol

example : judge symbolReturn roleValue stringReturn roleValue = .returned :=
  symbol_not_string
