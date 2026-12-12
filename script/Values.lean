import Rbs
import Lean.Data.Json

open Lean Rbs

-- Evaluate membership itself. A runtime value check is not a subtype query.
private def rowJson : Row → Json
  | .missing   => Json.mkObj []
  | .nilValue  => Json.mkObj [("id", .null)]
  | .integer n => Json.mkObj [("id", toJson n)]
  | .string s  => Json.mkObj [("id", toJson s)]

def main : IO Unit := do
  for scalar in [Scalar.integer, .string] do
    for required in [true, false] do
      for nullable in [false, true] do
        let t : Record := ⟨required, nullable, scalar⟩
        for row in [Row.missing, .nilValue, .integer 0, .string "s"] do
          let name := if scalar = .integer then "Integer" else "String"
          let result := Json.mkObj [("type", toJson name), ("required", toJson required),
            ("nullable", toJson nullable), ("row", rowJson row),
            ("accepts", toJson (decide (Accepts t row)))]
          IO.println result.compress
