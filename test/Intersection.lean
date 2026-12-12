import Rbs.Intersection

open Rbs.Intersection

private def num : Expr := .atom .integer
private def str : Expr := .atom .string
private def n (x : Int) : Expr := .atom (.literal (.integer x))
private def s (x : String) : Expr := .atom (.literal (.string x))
private def disjoint : Expr := .intersection num str
private def overlap : Expr := .intersection (.union (n 1) (n 2)) (.union (n 2) (n 3))

-- Empty sources substitute into every target. The converse requires an empty source.
example : isEmpty disjoint = true := by decide
example : witness disjoint num = none := by decide
example : witness disjoint disjoint = none := by decide
example : witness overlap disjoint = some (.integer 2) := by decide
example : isEmpty (.intersection (n 1) (s "1")) = true := by decide

-- An overlapping pair of unions retains only its common member.
example : witness overlap (n 2) = none := by decide
example : witness (n 2) overlap = none := by decide
example : witness overlap (n 1) = some (.integer 2) := by decide
example : isEmpty overlap = false := by decide

-- A nested empty branch does not make a union empty.
private def branch := Expr.union disjoint (.intersection str (s "only"))
example : isEmpty branch = false := by decide
example : witness branch num = some (.string "only") := by decide
example : witness branch (s "only") = none := by decide

-- Literal-only testing would miss these two disagreements.
example : witness (.intersection num (.union num str)) (.union (n 0) (n (-10))) =
    some (.integer 11) := by decide
example : witness (.intersection str str) (.union (s "") (s "ss")) =
    some (.string "sss") := by decide
