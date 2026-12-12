import Rbs.TypeBounds

open Rbs.TypeBounds

-- A method returning X? can have no path in its ordinary return type.
-- The upper bound still needs Lib::Gone.
example : present ([] : List String) [] = true ∧
    present ([] : List String) ["Lib::Gone"] = false := by decide +kernel

-- A duplicate path can make the ordinary scan sufficient for existence
-- even though it fails to enumerate the sites needed for a rewrite.
example : present ["Lib::Gone"] ["Lib::Gone", "Lib::Gone"] = true := by decide +kernel
example : present [("return", "Lib::Gone")]
    [("return", "Lib::Gone"), ("upper", "Lib::Gone")] = false := by decide +kernel
