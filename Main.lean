import Rbs
import Lean.Data.Json

open Lean Rbs

private def readRecord (req : Json) (key : String) : Except String Record := do
  let t ← req.getObjVal? key
  let required ← t.getObjValAs? Bool "required"
  let nullable ← t.getObjValAs? Bool "nullable"
  if (← t.getObj?).size != 2 then throw s!"unexpected field in {key}"
  return { required, nullable }

private def reasonName : Reason → String
  | .missingKey => "missing_key"
  | .nilValue   => "nil_value"

private def rowJson : Row → Json
  | .missing   => Json.mkObj []
  | .nilValue  => Json.mkObj [("id", .null)]
  | .integer i => Json.mkObj [("id", toJson i)]

private def judge (req : Json) (id : String) : Except String Json := do
  let source ← readRecord req "source"
  let target ← readRecord req "target"
  if (← req.getObj?).size != 3 then throw "unexpected request field"
  let failed := failures source target
  let fields := [("id", toJson id), ("ok", toJson (checkSpec source target)),
                 ("failed", toJson (failed.map reasonName))]
  match failed with
  | [] => return Json.mkObj fields
  | reason :: _ => return Json.mkObj (("witness", rowJson reason.witness) :: fields)

private def errorJson (id : Json) (message : String) : Json :=
  Json.mkObj [("id", id), ("error", toJson message)]

private def runLine (line : String) : Json :=
  match Json.parse line with
  | .error e => errorJson .null e
  | .ok req =>
    match req.getObjValAs? String "id" with
    | .error e => errorJson .null e
    | .ok id =>
      match judge req id with
      | .error e => errorJson (.str id) e
      | .ok result => result

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (runLine line).compress
    stdout.flush
