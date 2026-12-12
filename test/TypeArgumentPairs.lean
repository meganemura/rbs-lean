import Rbs.TypeArgumentPairs

open Rbs.TypeArgumentPairs

private def source : Entries :=
  [("left", ["String", "Integer"]), ("right", ["Integer", "String"])]

private def reversedAssociations : Entries :=
  [("right", ["String", "Integer"]), ("left", ["Integer", "String"])]

example : compare source source.reverse = .preserved := by decide
example : List.Perm (keys source) (keys reversedAssociations) := by
  exact List.Perm.swap _ _ []
example : arguments source = arguments reversedAssociations := by decide
example : compare source reversedAssociations =
    .different "left" (some ["String", "Integer"]) (some ["Integer", "String"]) := by decide

example : compare [("call", ["String", "Integer"])] [("call", ["Integer", "String"])] =
    .different "call" (some ["String", "Integer"]) (some ["Integer", "String"]) := by decide
example : compare [] [("call", ["String"])] = .different "call" none (some ["String"]) := by decide
example : compare [("call", ["String"]), ("call", ["Integer"])] [] = .ambiguous := by decide
