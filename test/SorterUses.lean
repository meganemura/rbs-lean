import Rbs.SorterUses

open Rbs.SorterUses

private def imported : List Binding := [("Comment", ["Prism", "Comment"])]
private def enclosing : Fallback := fun key => some ["RBS", "AST", key]

example : resolve (collect (contents false imported ["CommentBlock"])) enclosing "Comment" [] =
    some ["RBS", "AST", "Comment"] := by decide +kernel

example : resolve (collect (contents true imported ["CommentBlock"])) enclosing "Comment" [] =
    some ["Prism", "Comment"] := by decide +kernel

private def declarations : List Binding := [("Declarations", ["RBS", "AST", "Ruby", "Declarations"])]

example : resolve declarations (fun _ => none) "Declarations" ["ClassDecl", "SuperClass"] =
    some ["RBS", "AST", "Ruby", "Declarations", "ClassDecl", "SuperClass"] := by decide +kernel

example : resolve (collect (contents false declarations ([] : List Unit)))
    (fun _ => none) "Declarations" ["ClassDecl", "SuperClass"] = none := by decide +kernel

example : resolve [("Item", ["Lib", "Thing"])] (fun name => some [name]) "Item" [] =
    some ["Lib", "Thing"] := by decide +kernel
