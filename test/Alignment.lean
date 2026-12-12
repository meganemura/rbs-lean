import Rbs.Alignment

open Rbs.Alignment

private def req : Rbs.Record := ⟨true, false, .integer⟩
private def opt : Rbs.Record := ⟨false, false, .integer⟩
private def source : Fields := Std.TreeMap.ofList [("id", req), ("age", opt)]
private def reversed : Fields := Std.TreeMap.ofList [("age", opt), ("id", req)]
private def target : Fields := Std.TreeMap.ofList [("age", req), ("id", req)]

-- A positional zip of the original lists would have compared different keys.
example : verdict source reversed = some [] := by rfl
example : verdict source target = verdict reversed target := by rfl
example : verdict source target = some [⟨⟨"age", opt, req⟩, .missingKey⟩] := by rfl
example : verdict source (target.erase "id") = none := by rfl
example : verdict (source.erase "age") target = none := by rfl
example : verdict source ((target.erase "age").insert "Age" req) = none := by rfl

-- The failing key is absent. Its neighbor still needs a string in the source.
private def text : Rbs.Record := ⟨true, false, .string⟩
private def mixed := source.insert "id" text
private def missingAge : Rbs.Multi.Failure := ⟨⟨"age", opt, req⟩, .missingKey⟩
example : verdict mixed (target.insert "id" text) = some [missingAge] := by rfl
example : missingAge.witness (sample mixed) "id" = .string "s" := by rfl
example : missingAge.witness (sample mixed) "age" = .missing := by rfl
example : Rbs.failures text req = [.scalarType] := by rfl
example : ¬ Rbs.Accepts opt (.string "s") := by decide
