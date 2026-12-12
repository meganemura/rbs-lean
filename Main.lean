import Rbs.Multi
import Lean.Data.Json
import Std.Data.TreeSet.Basic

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

private def entry (key : String) : Row → Option (String × Json)
  | .missing   => none
  | .nilValue  => some (key, .null)
  | .integer i => some (key, toJson i)

private def result (id : String) (ok : Bool) (failed : List String)
    (witness : Option Json) : Json :=
  let fields := [("id", toJson id), ("ok", toJson ok), ("failed", toJson failed)]
  match witness with
  | none => Json.mkObj fields
  | some row => Json.mkObj (("witness", row) :: fields)

private def readFields (side : Json) : Except String Json := do
  let fields ← side.getObjVal? "fields"
  if (← side.getObj?).size != 1 then throw "unexpected field alongside fields"
  if (← fields.getObj?).isEmpty then throw "expected a nonempty field map"
  return fields

private def judgeMulti (id : String) (source target : Json) : Except String Json := do
  let s ← readFields source
  let t ← readFields target
  -- Lean's JSON objects use ordered maps, so the keys are distinct and sorted.
  let keys := (← s.getObj?).keys
  if keys != (← t.getObj?).keys then throw "source and target need the same keys"
  let fields ← keys.mapM fun key => do
    if key.isEmpty then throw "expected a nonempty key"
    return Multi.Field.mk key (← readRecord s key) (← readRecord t key)
  let some failed := Multi.verdict fields
    | throw "conflicting field types for the same key"
  let labels := failed.map fun d => d.field.key ++ ":" ++ reasonName d.reason
  let witness := failed.head?.map fun d =>
    Json.mkObj (keys.filterMap fun key => entry key (d.witness key))
  return result id failed.isEmpty labels witness

private def judge (req : Json) (id : String) : Except String Json := do
  if (← req.getObj?).size != 3 then throw "expected id, source and target"
  let s ← req.getObjVal? "source"
  let t ← req.getObjVal? "target"
  if (← s.getObj?).contains "fields" || (← t.getObj?).contains "fields" then
    return ← judgeMulti id s t
  let source ← readRecord req "source"
  let target ← readRecord req "target"
  let failed := failures source target
  let witness := failed.head?.map fun r => Json.mkObj (entry "id" r.witness).toList
  return result id (checkSpec source target) (failed.map reasonName) witness

private def errorJson (id : Json) (message : String) : Json :=
  Json.mkObj [("id", id), ("error", toJson message)]

-- Json.parse keeps only the last occurrence of a key. Scan the raw line with
-- Lean's string decoder before building maps. The normal parser still checks
-- the JSON grammar. This input check lies outside the substitution proof.
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def duplicateKeys : Parser Bool := do
  let mut stack : List (Std.TreeSet String) := []
  let mut duplicate := false
  while !(← isEof) do
    match ← any with
    | '{' => stack := ∅ :: stack
    | '}' => stack := stack.tail
    | '"' =>
      let key ← Json.Parser.str
      ws
      if (← peek?) == some ':' then
        if let seen :: outer := stack then
          if seen.contains key then
            if outer.isEmpty && key == "id" then fail "duplicate request id"
            duplicate := true
          stack := seen.insert key :: outer
    | _ => pure ()
  return duplicate

private def runLine (line : String) : Json :=
  let duplicate := duplicateKeys.run line
  match duplicate, Json.parse line with
  | .error e, _ | _, .error e => errorJson .null e
  | .ok repeated, .ok req =>
    match req.getObjValAs? String "id" with
    | .error e => errorJson .null e
    | .ok id =>
      if repeated then errorJson (.str id) "duplicate JSON key" else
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
