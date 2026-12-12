import Rbs.BoundTree

open Rbs.BoundTree

-- The proc traversal sees its return before the explicit self type.
private def procTree : Forest Nat :=
  .node none (.node (some 31) .done (.node (some 63) .done (.node (some 49) .done .done))) .done

example : walk procTree = [31, 63, 49] := by decide +kernel
example : exactSites procTree [31, 49, 63] = true := by decide +kernel
example : exactSites procTree [31, 63] = false := by decide +kernel
example : exactSites procTree [31, 31, 63] = false := by decide +kernel
example : exactSites procTree [31, 49, 63, 63] = false := by decide +kernel
