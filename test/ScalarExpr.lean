import Rbs.ScalarExpr

open Rbs.ScalarExpr

private def zero : Expr := .literal (.integer 0)
private def one : Expr := .literal (.integer 1)
private def text : Expr := .literal (.string "s")
private def digits : Expr := .literal (.string "1")
private def both : Expr := .union zero text

-- Matching the old samples 0 and "s" is insufficient for base types.
example : witness .integer both = some (.integer 1) := by decide
example : witness .string both = some (.string "ss") := by decide
example : witness .integer (.union zero (.union one (.literal (.integer (-7))))) =
    some (.integer 8) := by decide
example : witness .string (.union text (.literal (.string "ss"))) =
    some (.string "sss") := by decide

-- Integer and string literals are distinct even when they print alike.
example : witness one digits = some (.integer 1) := by decide
example : witness digits one = some (.string "1") := by decide
example : witness (.union zero digits) .integer = some (.string "1") := by decide

-- Reordering and duplication do not change inclusion.
example : witness both (.union text (.union text zero)) = none := by decide
example : witness (.union text (.union text zero)) both = none := by decide
example : witness (.union .integer zero) .integer = none := by decide
example : witness both (.union .string .integer) = none := by decide
example : witness (.union .string .integer) (.union .integer .string) = none := by decide

-- The string witness stays short even for large integer literals.
example : witness .string (.literal (.integer 1000000000000000000)) =
    some (.string "s") := by decide
