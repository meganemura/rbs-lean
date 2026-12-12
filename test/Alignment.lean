import Rbs.Alignment

open Rbs.Alignment

private def req : Rbs.Record := ⟨true, false⟩
private def opt : Rbs.Record := ⟨false, false⟩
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
