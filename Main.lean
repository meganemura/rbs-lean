import Rbs.Alignment
import Rbs.GenericArray
import Rbs.EnumCall
import Rbs.StaticEdit
import Rbs.OriginEdit
import Rbs.ArithmeticLocal
import Rbs.GuardedReceiver
import Rbs.PriceLookup
import Rbs.ReaderSwap
import Rbs.SwapSites
import Rbs.ConstructedReader
import Rbs.KeywordUpdate
import Rbs.UpdatePair
import Rbs.TypeArgumentPairs
import Rbs.TypeArgumentInventory
import Lean.Data.Json
import Std.Data.TreeSet.Basic

open Lean Rbs

private def readAtom : Json → Except String ScalarExpr.Expr
  | .str "Integer" => pure .integer
  | .str "String" => pure .string
  | .obj fields => do
    if fields.size != 1 then throw "expected only literal"
    match fields.get? "literal" with
    | some (.str s) => return .literal (.string s)
    | some n@(.num _) => return .literal (.integer (← n.getInt?))
    | _ => throw "expected an integer or string literal"
  | _ => throw "unsupported scalar type"

private def readUnion (j : Json) : Except String ScalarExpr.Expr := do
  let first :: rest := (← j.getArr?).toList | throw "expected a nonempty union"
  rest.foldlM (fun acc atom => do pure (.union acc (← readAtom atom))) (← readAtom first)

private def readRecord (req : Json) (key : String) : Except String Record := do
  let t ← req.getObjVal? key
  let required ← t.getObjValAs? Bool "required"
  let nullable ← t.getObjValAs? Bool "nullable"
  let obj ← t.getObj?
  let scalar : ScalarExpr.Expr ← match obj.get? "type" with
    | none | some (.str "Integer") => pure .integer
    | some (.str "String") => pure .string
    | some j@(.arr _) => readUnion j
    | _ => throw s!"expected Integer, String, or an array in {key}"
  if (obj.erase "type").size != 2 then throw s!"unexpected field in {key}"
  return { required, nullable, scalar }

private def reasonName : Reason → String
  | .missingKey => "missing_key"
  | .nilValue   => "nil_value"
  | .scalarType => "scalar_type"

private def entry (key : String) : Row → Option (String × Json)
  | .missing   => none
  | .nilValue  => some (key, .null)
  | .integer i => some (key, toJson i)
  | .string s  => some (key, toJson s)

private def result (id : String) (ok : Bool) (failed : List String)
    (witness : Option Json) : Json :=
  let fields := [("id", toJson id), ("ok", toJson ok), ("failed", toJson failed)]
  match witness with
  | none => Json.mkObj fields
  | some row => Json.mkObj (("witness", row) :: fields)

private def readFields (side : Json) : Except String Alignment.Fields := do
  let fields ← side.getObjVal? "fields"
  if (← side.getObj?).size != 1 then throw "unexpected field alongside fields"
  let keys := (← fields.getObj?).keys
  if keys.isEmpty then throw "expected a nonempty field map"
  let mut types : Alignment.Fields := ∅
  for key in keys do
    if key.isEmpty then throw "expected a nonempty key"
    types := types.insert key (← readRecord fields key)
  return types

private def judgeMulti (id : String) (source target : Json) : Except String Json := do
  let s ← readFields source
  let t ← readFields target
  let some failed := Alignment.verdict s t
    | throw "source and target need the same keys"
  let labels := failed.map fun d => d.field.key ++ ":" ++ reasonName d.reason
  let witness := failed.head?.map fun d =>
    Json.mkObj (s.keys.filterMap fun key => entry key (d.witness (Alignment.sample s) key))
  return result id failed.isEmpty labels witness

-- Keep ordinary unions as a single atom to preserve the established witness
-- order. Only scalar mode allows intersections, since they may be empty.
private partial def readScalar (j : Json) : Except String Intersection.Expr := do
  let items := (← j.getArr?).toList
  unless items.any (fun item => (item.getObjVal? "intersection").isOk) do
    return .atom (← readUnion j)
  let mut terms := []
  for item in items do
    if let .ok operands := item.getObjVal? "intersection" then
      if (← item.getObj?).size != 1 then throw "expected only intersection"
      let a :: b :: rest := (← operands.getArr?).toList
        | throw "expected at least two intersection operands"
      let initial := Intersection.Expr.intersection (← readScalar a) (← readScalar b)
      let term ← rest.foldlM (fun acc x => do pure (.intersection acc (← readScalar x))) initial
      terms := term :: terms
    else
      terms := Intersection.Expr.atom (← readAtom item) :: terms
  let first :: rest := terms.reverse | throw "expected a nonempty union"
  return rest.foldl Intersection.Expr.union first

private def judgeScalar (id : String) (source target : Json) : Except String Json := do
  let s ← readScalar source
  let t ← readScalar target
  let (answer, extra) := match s, t with
    | .atom a, .atom b => (ScalarExpr.witness a b, [])
    | _, _ => (Intersection.witness s t,
        [("source_empty", toJson (Intersection.isEmpty s)), ("target_empty", toJson (Intersection.isEmpty t))])
  let fields := ("id", toJson id) :: ("ok", toJson answer.isNone) :: extra
  match answer with
  | none => return Json.mkObj fields
  | some v =>
    let value := match v with
      | .integer n => toJson n
      | .string s => toJson s
    return Json.mkObj (("witness", value) :: fields)

private def readDomain (req : Json) (key : String) : Except String Reader.Domain := do
  let field ← readRecord req key
  unless field.required do throw s!"expected a required return in {key}"
  return ⟨field.nullable, field.scalar⟩

private def judgeObservation (req : Json) (id : String) : Except String Json := do
  if (← req.getObj?).size != 5 then throw "expected id, facts, generated, parameter and value"
  let f ← readDomain req "facts"
  let g ← readDomain req "generated"
  let p ← readDomain req "parameter"
  let v : Reader.Return ← match ← req.getObjVal? "value" with
    | .null => pure .nilValue
    | .str s => pure (.scalar (.string s))
    | n@(.num _) => pure (.scalar (.integer (← n.getInt?)))
    | _ => throw "expected an integer, string or nil observation"
  let rejected := Reader.rejections f g p v
  let labels := rejected.map fun
    | .facts => "facts"
    | .generated => "generated"
    | .parameter => "parameter"
  return result id rejected.isEmpty labels none

private def stringSet (j : Json) : Except String (List String) := do
  let values ← (← j.getArr?).toList.mapM Json.getStr?
  if values.isEmpty || !(values.Nodup) then throw "expected nonempty array of unique strings"
  return values

private def judgeEnum (req : Json) (id : String) : Except String Json := do
  if (← req.getObj?).size != 4 then throw "expected id, labels, writer and reader"
  let labels ← stringSet (← req.getObjVal? "labels")
  let writer : EnumWrite.Writer ← match ← req.getObjVal? "writer" with
    | .str "String" => pure .anyString
    | arr => pure (.literals (← stringSet arr))
  let reader ← readDomain req "reader"
  match EnumWrite.witness labels writer reader with
  | none => return result id true [] none
  | some s =>
    let read := (EnumWrite.decode labels s).row
    let pair := Json.mkObj (("written", toJson s) :: (entry "read" read).toList)
    return result id false ["decoded_value"] (some pair)

private def readMethod (j : Json) : Except String Rbs.Method.Contract := do
  let clauses := (← j.getArr?).toList
  if clauses.isEmpty then throw "expected a nonempty list of overloads"
  clauses.mapM fun clause => do
    if (← clause.getObj?).size != 2 then throw "expected argument and result"
    return ⟨← readDomain clause "argument", ← readDomain clause "result"⟩

private def readPolicy (req : Json) (key : String) : Except String Rbs.Method.Policy := do
  match ← req.getObjValAs? String key with
  | "union" => return .union
  | "first" => return .first
  | _ => throw s!"expected union or first in {key}"

private def judgeMethod (id : String) (req : Json) : Except String Json := do
  let replacement ← readMethod (← req.getObjVal? "source")
  let required ← readMethod (← req.getObjVal? "target")
  let policies : Rbs.Method.Policy × Rbs.Method.Policy ← match (← req.getObj?).size with
    | 3 => pure (.union, .union)
    | 5 => pure (← readPolicy req "source_policy", ← readPolicy req "target_policy")
    | _ => throw "expected both source_policy and target_policy, or neither"
  match Rbs.Method.Policy.witness policies.1 policies.2 replacement required with
  | none => return result id true [] none
  | some (.argument x) =>
    let w := Json.mkObj (entry "argument" x.row).toList
    return result id false ["argument"] (some w)
  | some (.result x y) =>
    let w := Json.mkObj ((entry "argument" x.row).toList ++ (entry "result" y.row).toList)
    return result id false ["result"] (some w)

private def staticReport (id : String) (extra : List (String × Json)) (verdict : StaticCall.Verdict) : Json :=
  let report := fun (selected : Json) (failures : List String) (detail : List (String × Json)) =>
    Json.mkObj ([("id", toJson id), ("selected", selected), ("ok", toJson failures.isEmpty),
      ("failed", toJson failures)] ++ extra ++ detail)
  match verdict with
  | .noMatch => report .null ["no_overload"] []
  | .accepted idx => report (toJson idx) [] []
  | .rejected idx row =>
    report (toJson idx) ["result"] [("witness", Json.mkObj (entry "result" row).toList)]

private def judgeStaticCall (id : String) (req : Json) (edit : Bool) : Except String Json := do
  if (← req.getObj?).size != 4 then throw "expected id, method and two types"
  let method ← readMethod (← req.getObjVal? "method")
  if edit then
    let before ← readDomain req "before"
    let after ← readDomain req "after"
    match StaticEdit.compare method before after with
    | none =>
      return Json.mkObj [("id", toJson id), ("previous", .null), ("selected", .null),
        ("ok", .bool false), ("failed", toJson ["no_baseline"])]
    | some (i, verdict) => return staticReport id [("previous", toJson i)] verdict
  let argument ← readDomain req "argument"
  let consumer ← readDomain req "consumer"
  return staticReport id [] (StaticCall.check method argument consumer)

private def readTuple (j : Json) : Except String Rbs.Tuple.Shape := do
  (← j.getArr?).toList.mapM fun item => do
    unless (← item.getObj?).contains "type" do throw "missing tuple element type"
    readDomain (Json.mkObj [("element", item)]) "element"

private def encodeValue : Reader.Return → Json
  | .nilValue => .null
  | .scalar (.integer n) => toJson n
  | .scalar (.string s) => toJson s

private def judgeArray (id : String) (req : Json) : Except String Json := do
  let access ← req.getObjValAs? String "access"
  if access == "overwrite" then
    if (← req.getObj?).size != 4 then throw "unexpected overwrite fields"
    let size ← req.getObjValAs? Nat "length"
    let index ← req.getObjValAs? Nat "index"
    let ok := GenericArray.isOverwrite size index
    return result id ok (if ok then [] else ["extends"]) none
  let fields := if access == "guarded_assign" then 6 else if access == "assign" then 5 else 4
  if (← req.getObj?).size != fields then throw "unexpected array fields"
  for key in ["source", "target"] do
    unless (← (← req.getObjVal? key).getObj?).contains "type" do throw "missing element type"
  let a ← readDomain req "source"
  let b ← readDomain req "target"
  if access == "guarded_assign" then
    let minimum ← req.getObjValAs? Nat "minimum"
    let index ← req.getObjValAs? Nat "index"
    let ok := GenericArray.guardedStoreSafe minimum index a b
    return result id ok (if ok then [] else ["store"]) none
  let mode : GenericArray.Access ← match access with
    | "read" => pure .read
    | "append" => pure .append
    | "assign" => pure (.assign (← req.getObjValAs? Nat "index"))
    | _ => throw "expected read, append or assign"
  let failure := fun reason v =>
    result id false [reason] (some (Json.mkObj [("before", .arr #[]), ("value", encodeValue v),
      ("index", toJson (GenericArray.offset mode []))]))
  match GenericArray.witness mode a b with
  | none => return result id true [] none
  | some (.read v) => return result id false ["read"] (some (.arr #[encodeValue v]))
  | some (.write v) => return failure "write" v
  | some (.gap v) => return failure "gap" v

private def judgeTuple (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 4 then throw "expected id, source, target and access"
  let access ← req.getObjValAs? String "access"
  let mode : Rbs.Tuple.Access ← match access with
    | "read" => pure .read
    | "shared" => pure .shared
    | _ => throw "expected read or shared"
  let a ← readTuple (← req.getObjVal? "source")
  let b ← readTuple (← req.getObjVal? "target")
  match Rbs.Tuple.check mode a b with
  | .ok => return result id true [] none
  | .readFailure xs => return result id false ["read"] (some (toJson (xs.map encodeValue)))
  | .writeFailure xs i v =>
    let w := Json.mkObj [("before", toJson (xs.map encodeValue)), ("index", toJson i), ("value", encodeValue v)]
    return result id false ["write"] (some w)

private def readCopies (req : Json) : Except String OriginEdit.Program := do
  let reads ← req.getObjValAs? (List String) "reads"
  let pairs ← req.getObjValAs? (List (List String)) "copies"
  let copies ← pairs.mapM fun p => do
    let [dst, src] := p | throw "expected a destination and a source"
    pure (dst, src)
  if (reads ++ pairs.flatten).any String.isEmpty then throw "expected nonempty names"
  return ⟨copies, reads⟩

private def readSide (req : Json) (key : String) : Except String OriginEdit.Program := do
  let side ← req.getObjVal? key
  if (← side.getObj?).size != 2 then throw "expected copies and reads"
  readCopies side

private def judgeOrigins (id : String) (req : Json) (edit : Bool) : Except String Json := do
  if (← req.getObj?).size != 4 then throw "expected id, parameters and two origin fields"
  let ps ← req.getObjValAs? (List String) "parameters"
  unless ps.Nodup do throw "duplicate parameter"
  if ps.any String.isEmpty then throw "expected nonempty names"
  if edit then
    let a ← readSide req "before"
    let b ← readSide req "after"
    match OriginEdit.check ps a b with
    | .unbound => return result id false ["unbound"] none
    | .preserved xs =>
      return Json.mkObj [("id", toJson id), ("ok", .bool true), ("failed", .arr #[]),
        ("positions", toJson (xs.map Fin.val))]
    | .changed xs ys =>
      let witness := Json.mkObj [("before", toJson (xs.map Fin.val)), ("after", toJson (ys.map Fin.val))]
      return result id false ["positions"] (some witness)
  let p ← readCopies req
  match Origins.positions ps p.copies p.reads with
  | none => return result id false ["unbound"] none
  | some indices =>
    return Json.mkObj [("id", toJson id), ("ok", .bool true), ("failed", .arr #[]),
      ("positions", toJson (indices.map Fin.val))]

private def judgeTupleEdit (id : String) (req : Json) : Except String Json := do
  let guarded := (← req.getObj?).contains "nullable"
  if (← req.getObj?).size != (if guarded then 5 else 4) then throw "unexpected tuple edit fields"
  let n := (← readTuple (← req.getObjVal? "source")).length
  let side := fun key => do
    let part ← req.getObjVal? key
    if (← part.getObj?).size != (if guarded then 3 else 2) then throw "unexpected effect fields"
    let writes ← part.getObjValAs? (List Nat) "writes"
    let read ← part.getObjValAs? Nat "read"
    if writes.isEmpty || (read :: writes).any (· >= n) then throw "expected in-bounds writes and read"
    let prior ← if guarded then part.getObjValAs? (List Nat) "prior" else pure []
    unless writes.take prior.length == prior do throw "expected a prefix of writes"
    pure (⟨⟨writes, read⟩, prior⟩ : Rbs.Tuple.Guarded)
  let a ← side "before"
  let b ← side "after"
  if guarded then
    let nullable ← req.getObjValAs? Bool "nullable"
    match Rbs.Tuple.guardFailure n nullable a b with
    | none => return result id true [] none
    | some "origins" => pure ()
    | some reason =>
      let events := fun (s : Rbs.Tuple.Guarded) =>
        if reason == "writes" then s.normal.writes else s.prefixWrites
      let diff := Json.mkObj [("before", toJson (events a)), ("after", toJson (events b))]
      return result id false [reason] (some diff)
  let before := Rbs.Tuple.tags n a.normal
  let after := Rbs.Tuple.tags n b.normal
  if before = after then return result id true [] none
  let encode := fun (p : List Nat × Option Nat) =>
    Json.mkObj [("array", toJson p.1), ("argument", toJson p.2)]
  let diff := Json.mkObj [("before", encode before), ("after", encode after)]
  return result id false ["origins"] (some diff)

private def readBoundValue : Json → Except String Reader.Return
  | .null => pure .nilValue
  | .str s => pure (.scalar (.string s))
  | n@(.num _) => do return .scalar (.integer (← n.getInt?))
  | _ => throw "expected an integer, string or nil"

private def readBindingName (obj : Json) : Except String String := do
  let label ← obj.getObjValAs? String "name"
  if label.isEmpty then throw "empty keyword label"
  return label

private def readSlot (req : Json) (key : String) : Except String Binding.Slot := do
  let obj ← req.getObjVal? key
  let fields ← obj.getObj?
  if (fields.erase "default").size != 1 then throw "expected domain and optional default"
  let fallback ← (fields.get? "default").mapM readBoundValue
  return ⟨← readDomain obj "domain", fallback⟩

private def readArguments (req : Json) (key : String) : Except String Binding.Call := do
  let fields ← (← req.getObjVal? key).getObj?
  unless ((fields.erase "positional").erase "keyword").isEmpty do throw "unexpected argument field"
  let p ← (fields.get? "positional").mapM readBoundValue
  let k ← (fields.get? "keyword").mapM fun kw => do
    if (← kw.getObj?).size != 2 then throw "expected keyword name and value"
    return (← readBindingName kw, ← readBoundValue (← kw.getObjVal? "value"))
  return ⟨p, k⟩

private def encodeBound : Binding.Bound → Json
  | .given x => Json.mkObj [("given", encodeValue x)]
  | .defaulted x => Json.mkObj [("default", encodeValue x)]

private def encodeFrame (f : Binding.Frame) : Json :=
  Json.mkObj [("positional", encodeBound f.1), ("keyword", encodeBound f.2)]

private def judgeBinding (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 6 then throw "expected id, positional, name, keyword, before and after"
  let sig : Binding.Signature := ⟨← readSlot req "positional", ← readBindingName req, ← readSlot req "keyword"⟩
  let a ← readArguments req "before"
  let b ← readArguments req "after"
  match Binding.check sig a b with
  | .invalid => return result id false ["invalid_call"] none
  | .preserved x =>
    return Json.mkObj [("id", toJson id), ("ok", .bool true), ("failed", .arr #[]), ("bindings", encodeFrame x)]
  | .changed x y =>
    let witness := Json.mkObj [("before", encodeFrame x), ("after", encodeFrame y),
      ("same_values", toJson (decide (Binding.values x = Binding.values y)))]
    return result id false ["bindings"] (some witness)

private def readContract (req : Json) (key : String) : Except String CallShape.Contract := do
  let obj ← req.getObjVal? key
  if (← obj.getObj?).size != 4 then throw "expected positional, name, keyword and result"
  return ⟨← readRecord obj "positional", ← readBindingName obj, ← readRecord obj "keyword",
    ← readDomain obj "result"⟩

private def slotReason (slot : String) : Reason → String
  | .missingKey => slot ++ "_required"
  | .nilValue => slot ++ "_nil"
  | .scalarType => slot ++ "_type"

private def callIssue : CallShape.Issue → String
  | .positional r => slotReason "positional" r
  | .keyword r => slotReason "keyword" r
  | .label => "keyword_name"
  | .result => "result"

private def encodeArguments (args : Binding.Call) (fields : List (String × Json)) : Json :=
  let p := args.positional.map fun v => ("positional", encodeValue v)
  let k := args.keyword.map fun (name, v) =>
    ("keyword", Json.mkObj [("name", toJson name), ("value", encodeValue v)])
  Json.mkObj (p.toList ++ k.toList ++ fields)

private def encodeCall (w : CallShape.Witness) : Json :=
  encodeArguments w.args (w.result.map fun v => ("result", encodeValue v)).toList

private def judgeCallShape (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 3 then throw "expected id, source and target"
  let a ← readContract req "source"
  let b ← readContract req "target"
  match CallShape.witness a b with
  | none => return result id true [] none
  | some w => return result id false [callIssue w.issue] (some (encodeCall w))

private partial def readArithmeticTerm (allowKeyword : Bool) : Json → Except String Arithmetic.Expr
  | .str "amount" => return .amount
  | j@(.num _) => do return .literal (← j.getInt?)
  | .obj fields => do
    unless allowKeyword do throw "no keyword in this method"
    let some x := fields.get? "or" | throw "expected a keyword fallback"
    if fields.size != 1 then throw "unexpected keyword fallback fields"
    return .keywordOr (← x.getInt?)
  | .arr xs => do
    let [.str "+", a, b] := xs.toList | throw "expected a binary addition"
    return .add (← readArithmeticTerm allowKeyword a) (← readArithmeticTerm allowKeyword b)
  | _ => throw "unsupported integer expression"

private def readArithmetic := readArithmeticTerm true

private partial def readOpenExpr : Json → Except String Arithmetic.OpenExpr
  | .str "local" => return .read
  | .arr xs => do
    let [.str "+", a, b] := xs.toList | throw "expected a binary addition"
    return .add (← readOpenExpr a) (← readOpenExpr b)
  | other => do return .plain (← readArithmetic other)

private def readComputation (req : Json) (key : String) : Except String Arithmetic.Method := do
  let obj ← req.getObjVal? key
  let fields ← obj.getObj?
  if (fields.erase "let").size != 2 then throw "expected default, optional let and body"
  let d ← obj.getObjVal? "default"
  let fallback ← if d == .null then pure none else some <$> d.getInt?
  let body ← obj.getObjVal? "body"
  match fields.get? "let" with
  | none => return ⟨fallback, ← readArithmetic body⟩
  | some init => return Arithmetic.inlineLocal ⟨fallback, ← readArithmetic init, ← readOpenExpr body⟩

private def judgeArithmetic (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 4 then throw "expected id, name, before and after"
  let name ← readBindingName req
  let a ← readComputation req "before"
  let b ← readComputation req "after"
  match Arithmetic.witness a b with
  | none => return result id true [] none
  | some i =>
    let output := [("before", toJson (Arithmetic.run a i)), ("after", toJson (Arithmetic.run b i))]
    let witness := encodeArguments (Arithmetic.call name i) output
    return result id false ["result"] (some witness)

private def readBranch (j : Json) : Except String Piecewise.Branch := do
  if j == .null then return none
  return some (← readArithmeticTerm false j)

private def readZeroTest : String → Except String Piecewise.Test
  | "<" => pure .lt
  | "<=" => pure .le
  | "==" => pure .eq
  | "!=" => pure .ne
  | ">=" => pure .ge
  | ">" => pure .gt
  | _ => throw "expected a comparison with zero"

private def readPrice (obj : Json) : Except String Piecewise.Method := do
  if (← obj.getObj?).size != 2 then throw "expected guards and last"
  let guards ← (← (← obj.getObjVal? "guards").getArr?).toList.mapM fun g => do
    if (← g.getObj?).size != 2 then throw "expected test and result"
    let test ← readZeroTest (← g.getObjValAs? String "test")
    return (test, ← readBranch (← g.getObjVal? "result"))
  return ⟨guards, ← readBranch (← obj.getObjVal? "last")⟩

private def signName : Piecewise.Sign → String
  | .negative => "negative"
  | .zero => "zero"
  | .positive => "positive"

private def priceReport (m : Piecewise.Method) : Json :=
  Json.mkObj [("nil_signs", toJson ((Piecewise.nilSigns m).map signName)),
    ("nonnegative_safe", toJson (Piecewise.nonnegativeSafe m))]

private def judgePiecewise (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 3 then throw "expected id, before and after"
  let a ← readPrice (← req.getObjVal? "before")
  let b ← readPrice (← req.getObjVal? "after")
  let common := [("id", toJson id), ("before", priceReport a), ("after", priceReport b)]
  match Piecewise.witness a b with
  | none => return Json.mkObj (common ++ [("ok", .bool true), ("failed", .arr #[])])
  | some n =>
    let witness := Json.mkObj [("amount", toJson n), ("before", toJson (Piecewise.run a n)),
      ("after", toJson (Piecewise.run b n))]
    return Json.mkObj (common ++ [("ok", .bool false), ("failed", toJson ["result"]), ("witness", witness)])

private structure PriceGroup where
  methods : List Piecewise.Method
  extra : List (String × Json)

private def readPrices (js : Json) : Except String PriceGroup := do
  if let .arr rows := js then
    let methods ← rows.toList.mapM readPrice
    if methods.isEmpty then throw "expected at least one implementation"
    return ⟨methods, []⟩
  if (← js.getObj?).size != 2 then throw "expected target and classes"
  let target ← js.getObjValAs? String "target"
  let ds ← (← (← js.getObjVal? "classes").getArr?).toList.mapM fun j => do
    if (← j.getObj?).size != 3 then throw "expected name, parent and body"
    let name ← j.getObjValAs? String "name"
    if name.isEmpty then throw "expected a nonempty name"
    let parent ← j.getObjValAs? (Option String) "parent"
    let body ← j.getObjVal? "body"
    let m ← if body == .null then pure none else some <$> readPrice body
    return PriceLookup.Decl.mk name parent m
  let some cs := PriceLookup.compile ds | throw "expected unique classes, roots defining the method and parents first"
  let methods := PriceLookup.candidates target cs
  if methods.isEmpty then throw "unrepresented target"
  let routes := (PriceLookup.routes target cs).map fun r =>
    Json.mkObj [("receiver", toJson r.1), ("owner", toJson r.2.owner)]
  return ⟨methods, [("routes", toJson routes)]⟩

private def copyNames (ps : List String) (p : OriginEdit.Program) :=
  ps ++ p.reads ++ p.copies.flatMap fun c => [c.1, c.2]

private def selectReceiver (dispatch : Json) (integers : List String) :
    Except String (Nat × PriceGroup) := do
  if (← dispatch.getObj?).size != 4 then throw "expected parameters, copies, reads and groups"
  let rs ← dispatch.getObjValAs? (List String) "parameters"
  unless rs.Nodup do throw "duplicate receiver parameter"
  if rs.any String.isEmpty then throw "expected nonempty receiver names"
  let p ← readCopies dispatch
  if (copyNames rs p).any integers.contains then throw "receiver and Integer locals overlap"
  let groups ← (← (← dispatch.getObjVal? "groups").getArr?).toList.mapM readPrices
  if h : groups.length = rs.length then
    let get := fun i : Fin rs.length => groups.get (i.cast h.symm)
    let some (r, methods) := GuardedReceiver.select rs p (fun i => (get i).methods) | throw "expected one bound receiver"
    return (r.val, ⟨methods, (get r).extra⟩)
  else throw "expected one group per receiver parameter"

private def judgeGuardedCopies (id : String) (req : Json) (guard : Piecewise.Test) : Except String Json := do
  let flow ← req.getObjVal? "flow"
  if (← flow.getObj?).size != 4 then throw "expected parameters, checked, copies and reads"
  let ps ← flow.getObjValAs? (List String) "parameters"
  unless ps.Nodup do throw "duplicate parameter"
  if ps.any String.isEmpty then throw "expected nonempty names"
  let checked ← flow.getObjValAs? String "checked"
  let p ← readCopies flow
  let [name] := p.reads | throw "expected one local read"
  let some [i] := Origins.positions ps p.copies p.reads | throw "unbound local"
  if h : ps.idxOf checked < ps.length then
    let f : GuardedCopies.Flow ps := ⟨⟨ps.idxOf checked, h⟩, p.copies, name⟩
    let (extra, group) ← if (← req.getObj?).contains "dispatch" then do
        let (r, ms) ← selectReceiver (← req.getObjVal? "dispatch") (copyNames ps p)
        pure ([("receiver_origin", toJson r)], ms)
      else pure ([], ← readPrices (← req.getObjVal? "methods"))
    let common := [("id", toJson id), ("origin", toJson i.val)] ++ extra ++ group.extra
    match GuardedCopies.witness f i guard group.methods with
    | none => return Json.mkObj (common ++ [("ok", .bool true), ("failed", .arr #[])])
    | some (k, n) =>
      let inputs := List.ofFn (GuardedCopies.inputs i guard n)
      let w := Json.mkObj [("index", toJson k), ("amount", toJson n), ("inputs", toJson inputs)]
      return Json.mkObj (common ++ [("ok", .bool false), ("failed", toJson ["nil_result"]), ("witness", w)])
  else throw "expected guard on a parameter"

private def judgeGuardedPrice (id : String) (req : Json) : Except String Json := do
  let flow := (← req.getObj?).contains "flow"
  if (← req.getObj?).size != (if flow then 4 else 3) then throw "unexpected guarded price fields"
  let guard ← readZeroTest (← req.getObjValAs? String "guard")
  if flow then return ← judgeGuardedCopies id req guard
  let group ← readPrices (← req.getObjVal? "methods")
  let common := [("id", toJson id)] ++ group.extra
  match GuardedPrice.witness guard group.methods with
  | none => return Json.mkObj (common ++ [("ok", .bool true), ("failed", .arr #[])])
  | some (i, n) =>
    let w := Json.mkObj [("index", toJson i), ("amount", toJson n)]
    return Json.mkObj (common ++ [("ok", .bool false), ("failed", toJson ["nil_result"]), ("witness", w)])

private def judgeGenericReader (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 6 then throw "expected id, owner, parent, parameters, result and arguments"
  let owner ← req.getObjValAs? String "owner"
  let parent ← req.getObjValAs? String "parent"
  let ps ← req.getObjValAs? (List String) "parameters"
  let resultVar ← req.getObjValAs? String "result"
  let args ← req.getObjValAs? (List String) "arguments"
  if ([owner, parent, resultVar] ++ ps ++ args).any String.isEmpty then throw "expected nonempty names and arguments"
  let reader : GenericReader.Reader := ⟨owner, ps, resultVar⟩
  unless GenericReader.Layout reader args do throw "expected distinct formals, a bound result and matching arity"
  match GenericReader.instantiate reader parent args with
  | none => return result id false ["owner"] none
  | some (i, t) =>
    return Json.mkObj [("id", toJson id), ("ok", .bool true), ("failed", .arr #[]),
      ("owner", toJson owner), ("index", toJson i), ("type", toJson t)]

private def judgeReaderSwap (id : String) (req : Json) : Except String Json := do
  let recorded := (← req.getObj?).contains "origins"
  if (← req.getObj?).size != (if recorded then 7 else 6) then throw "unexpected reader swap fields"
  let owner ← req.getObjValAs? String "owner"
  let [x, y] ← req.getObjValAs? (List String) "parameters" | throw "expected two parameters"
  let reordered ← req.getObjValAs? (List String) "reordered"
  if x == y || reordered != [y, x] then throw "expected the two distinct formals in reverse order"
  let [a, b] ← req.getObjValAs? (List String) "before" | throw "expected two original arguments"
  let [c, d] ← req.getObjValAs? (List String) "after" | throw "expected two edited arguments"
  if [owner, x, y, a, b, c, d].any String.isEmpty then throw "expected nonempty names and arguments"
  let orders := ReaderSwap.possible (a, b) (c, d)
  if orders.isEmpty then throw "expected a permutation of existing arguments"
  let ok := orders.contains true
  let common := [("id", toJson id), ("ok", toJson ok), ("failed", toJson (if ok then [] else [x, y]))]
  unless recorded do
    let options := orders.map fun move => if move then [1, 0] else [0, 1]
    return Json.mkObj (common ++ [("possible", toJson options)])
  let swapped ← match ← req.getObjValAs? (List Nat) "origins" with
    | [0, 1] => pure false
    | [1, 0] => pure true
    | _ => throw "expected the two argument origins"
  if ReaderSwap.applyEdit swapped (a, b) != (c, d) then throw "inconsistent argument origins"
  return Json.mkObj (common ++ [("universal", toJson swapped)])

private def judgeSwapSites (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 5 then throw "expected id, before, after, sites and tail"
  let before ← req.getObjValAs? String "before"
  let after ← req.getObjValAs? String "after"
  let tail ← req.getObjValAs? String "tail"
  let rows ← req.getObjValAs? (List (List String)) "sites"
  if rows.isEmpty then throw "expected a formal site"
  let sites ← rows.zipIdx.mapM fun (row, i) => do
    let [leading, x, sep, y] := row | throw "expected leading, left, separator and right"
    if x.isEmpty || sep.isEmpty || y.isEmpty then throw "empty slot or separator"
    let choices := if i = 0 then [true] else [false, true]
    return SwapSites.Site.mk leading.toList x.toList sep.toList y.toList choices
  match SwapSites.check sites tail.toList before.toList after.toList with
  | none => return result id false ["source"] none
  | some plans => return Json.mkObj [("id", toJson id), ("ok", .bool true), ("failed", .arr #[]),
      ("choices", toJson plans)]

private def readConstructor (req : Json) : Except String KeywordReaders.Constructor := do
  let ps ← req.getObjValAs? (List String) "parameters"
  let rs ← req.getObjValAs? (List String) "readers"
  if rs.isEmpty || (ps ++ rs).any (fun n => n.isEmpty || n.startsWith "@") then
    throw "expected readers and nonempty keyword names"
  unless ps.Nodup ∧ rs.Nodup do throw "duplicate parameter or reader"
  unless rs.all ps.contains do throw "expected a parameter per reader"
  let writes ← (← req.getObjValAs? (List (List String)) "writes").mapM fun pair => do
    let [dst, src] := pair | throw "expected a field and a keyword"
    unless (rs.map KeywordReaders.field).contains dst && ps.contains src do
      throw "expected a known field and parameter"
    pure (dst, src)
  return ⟨ps, writes, rs⟩

private def judgeKeywordUpdate (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 5 then throw "expected constructor, defaults, forward and supplied"
  let program ← req.getObjVal? "constructor"
  if (← program.getObj?).size != 3 then throw "expected parameters, writes and readers"
  let c ← readConstructor program
  unless c.parameters.Perm c.readers do throw "expected one parameter per reader"
  unless (KeywordReaders.sources c).isSome do throw "uninitialized reader"
  let supplied ← req.getObjValAs? (List String) "supplied"
  unless supplied.Nodup ∧ supplied.all c.readers.contains do throw "invalid supplied keywords"
  let defaults ← req.getObjVal? "defaults"
  let forward ← req.getObjVal? "forward"
  if (← defaults.getObj?).size != c.readers.length || (← forward.getObj?).size != c.parameters.length then
    throw "expected one default and one forwarded argument per key"
  let bindings ← c.readers.mapM fun k => do
    let d ← defaults.getObjValAs? String k
    let [kind, name] ← forward.getObjValAs? (List String) k | throw "expected a source and a name"
    unless c.readers.contains d && c.readers.contains name do throw "unknown keyword"
    let f ← match kind with
      | "local" => pure (KeywordUpdate.Forward.localVar name)
      | "old" => pure (.oldRead name)
      | _ => throw "unknown forwarding mode"
    return (k, (d, f))
  let lookup := fun k => (bindings.lookup k).getD (k, KeywordUpdate.Forward.localVar k)
  let u : KeywordUpdate.Update := ⟨c, fun k => (lookup k).1, fun k => (lookup k).2⟩
  let has := fun k => supplied.contains k
  let some tags := KeywordUpdate.origins u has | throw "missing origins"
  let sources := tags.map fun
    | .old name => ["old", name]
    | .supplied name => ["supplied", name]
  let ok := decide (KeywordUpdate.Matches u has)
  let universal := decide (KeywordUpdate.Matches u (fun _ => false) ∧ KeywordUpdate.Matches u (fun _ => true))
  return Json.mkObj [("id", toJson id), ("ok", toJson ok), ("sources", toJson sources),
    ("universal", toJson universal), ("failed", toJson (if ok then [] else ["routing"]))]

private def judgeConstructedReader (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 9 then throw "unexpected constructed reader fields"
  let program ← req.getObjVal? "constructor"
  if (← program.getObj?).size != 3 then throw "expected parameters, writes and readers"
  let c ← readConstructor program
  let name ← req.getObjValAs? String "reader"
  let some source := ConstructedReader.atIndex (KeywordReaders.sources c) (c.readers.idxOf name)
    | throw "unknown or uninitialized reader"
  let owner ← req.getObjValAs? String "owner"
  let parent ← req.getObjValAs? String "parent"
  let formals ← req.getObjValAs? (List String) "formals"
  let args ← req.getObjValAs? (List String) "arguments"
  if owner != parent || (owner :: formals ++ args).any String.isEmpty then throw "expected a common named owner"
  let inputs ← req.getObjVal? "inputs"
  for (key, value) in (← inputs.getObj?).toList do
    unless c.parameters.contains key && formals.contains (← value.getStr?) do
      throw "expected declared input variables"
  let input ← inputs.getObjValAs? String source
  let output ← req.getObjValAs? String "output"
  let resolve := fun v => GenericReader.instantiate ⟨owner, formals, v⟩ parent args
  let some (j, a) := resolve input | throw "invalid input type arguments"
  let some (k, b) := resolve output | throw "invalid result type arguments"
  let failed := (if source == name then [] else ["routing"]) ++ (if j == k then [] else ["slot"])
  return Json.mkObj [("id", toJson id), ("ok", toJson failed.isEmpty), ("failed", toJson failed),
    ("source", toJson source), ("input_slot", toJson j), ("output_slot", toJson k),
    ("input_type", toJson a), ("output_type", toJson b), ("same_type", toJson (a == b))]

private def judgeKeywordReaders (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 5 then throw "expected id, parameters, keywords, writes and readers"
  let c ← readConstructor req
  let keys ← req.getObjValAs? (List String) "keywords"
  if keys.any (fun n => n.isEmpty || n.startsWith "@") then throw "expected nonempty keyword names"
  unless keys.Nodup do throw "duplicate supplied keyword"
  let ps := c.parameters
  let rs := c.readers
  let some sources := KeywordReaders.sources c | throw "uninitialized reader"
  unless ps.Perm keys do return result id false ["keywords"] none
  let ok := decide (sources = rs)
  return Json.mkObj [("id", toJson id), ("ok", toJson ok), ("sources", toJson sources),
    ("failed", toJson (if ok then [] else ["routing"]))]

-- Each program names the calls it makes. Links say which identity on one
-- program is the same call as which identity on the other. Null is an
-- omission belonging to that program. A missing row is incomplete evidence.
private def judgeTypeArgumentPairs (id : String) (req : Json) : Except String Json := do
  if (← req.getObj?).size != 6 then throw "expected id, beforeCalls, afterCalls, links, before and after"
  let beforeCalls ← req.getObjValAs? (List String) "beforeCalls"
  let afterCalls ← req.getObjValAs? (List String) "afterCalls"
  if (beforeCalls ++ afterCalls).any String.isEmpty then throw "expected nonempty call site names"
  unless beforeCalls.Nodup && afterCalls.Nodup do throw "duplicate call site"
  let links ← req.getObjValAs? (List (String × String)) "links"
  let readSide (key : String) (calls : List String) :
      Except String (List TypeArgumentInventory.Row) := do
    let rows ← req.getObjValAs? (List TypeArgumentInventory.Row) key
    unless calls.Perm (rows.map Prod.fst) && (rows.map Prod.fst).Nodup do
      throw s!"{key} must report each call of its program exactly once"
    return rows
  let before ← readSide "before" beforeCalls
  let after ← readSide "after" afterCalls
  match TypeArgumentInventory.judge beforeCalls afterCalls links before after with
  | .preserved => return result id true [] none
  | .coverage => return result id false ["coverage"] none
  | .correspondence => return result id false ["correspondence"] none
  | .different beforeSite afterSite old new =>
    let witness := Json.mkObj [("site", toJson beforeSite), ("afterSite", toJson afterSite),
      ("before", toJson old), ("after", toJson new)]
    return result id false ["type_arguments"] (some witness)

private inductive Mode where
  | keywordUpdate
  | constructedReader
  | keywordReaders
  | swapSites
  | typeArgumentPairs
  | readerSwap
  | genericReader
  | guardedPrice
  | piecewise
  | arithmetic
  | callShape
  | bindingEdit
  | origins
  | originEdit
  | tuple
  | genericArray
  | tupleEdit
  | record
  | scalar
  | observe
  | enumWrite
  | method
  | staticCall
  | staticEdit

private def judge (mode : Mode) (req : Json) (id : String) : Except String Json := do
  if let .keywordUpdate := mode then return ← judgeKeywordUpdate id req
  if let .constructedReader := mode then return ← judgeConstructedReader id req
  if let .keywordReaders := mode then return ← judgeKeywordReaders id req
  if let .swapSites := mode then return ← judgeSwapSites id req
  if let .typeArgumentPairs := mode then return ← judgeTypeArgumentPairs id req
  if let .readerSwap := mode then return ← judgeReaderSwap id req
  if let .genericReader := mode then return ← judgeGenericReader id req
  if let .guardedPrice := mode then return ← judgeGuardedPrice id req
  if let .piecewise := mode then return ← judgePiecewise id req
  if let .arithmetic := mode then return ← judgeArithmetic id req
  if let .callShape := mode then return ← judgeCallShape id req
  if let .bindingEdit := mode then return ← judgeBinding id req
  if let .origins := mode then return ← judgeOrigins id req false
  if let .originEdit := mode then return ← judgeOrigins id req true
  if let .genericArray := mode then return ← judgeArray id req
  if let .tupleEdit := mode then return ← judgeTupleEdit id req
  if let .tuple := mode then return ← judgeTuple id req
  if let .staticCall := mode then return ← judgeStaticCall id req false
  if let .staticEdit := mode then return ← judgeStaticCall id req true
  if let .enumWrite := mode then return ← judgeEnum req id
  if let .method := mode then return ← judgeMethod id req
  if let .observe := mode then return ← judgeObservation req id
  if (← req.getObj?).size != 3 then throw "expected id, source and target"
  let s ← req.getObjVal? "source"
  let t ← req.getObjVal? "target"
  if let .scalar := mode then return ← judgeScalar id s t
  if (← s.getObj?).contains "fields" || (← t.getObj?).contains "fields" then
    return ← judgeMulti id s t
  let source ← readRecord req "source"
  let target ← readRecord req "target"
  let failed := failures source target
  let witness := failed.head?.map fun r => Json.mkObj (entry "id" (r.witness source target)).toList
  return result id (checkSpec source target) (failed.map reasonName) witness

private def errorJson (id : Json) (message : String) : Json :=
  Json.mkObj [("id", id), ("error", toJson message)]

-- Json.parse rejects a repeated key without saying which request the line
-- held, so scan the raw line with Lean's string decoder first and keep the
-- top-level id. The normal parser still checks the JSON grammar of a line
-- without a repeated key. This input check lies outside the substitution proof.
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def duplicateKeys : Parser (Bool × Option String) := do
  let mut stack : List (Std.TreeSet String) := []
  let mut duplicate := false
  let mut id : Option String := none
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
          if outer.isEmpty && key == "id" then
            skip
            ws
            if (← peek?) == some '"' then
              skip
              id := some (← Json.Parser.str)
    | _ => pure ()
  return (duplicate, id)

private def runLine (mode : Mode) (line : String) : Json :=
  match duplicateKeys.run line with
  | .error e => errorJson .null e
  | .ok (true, some id) => errorJson (.str id) "duplicate JSON key"
  | .ok _ =>
  match Json.parse line with
  | .error e => errorJson .null e
  | .ok req =>
    match req.getObjValAs? String "id" with
    | .error e => errorJson .null e
    | .ok id =>
      match judge mode req id with
      | .error e => errorJson (.str id) e
      | .ok result => result

def main (args : List String) : IO UInt32 := do
  let mode? := match args with
    | [] => some Mode.record
    | ["--keyword-update"] => some Mode.keywordUpdate
    | ["--constructed-reader"] => some Mode.constructedReader
    | ["--keyword-readers"] => some Mode.keywordReaders
    | ["--swap-sites"] => some Mode.swapSites
    | ["--type-argument-pairs"] => some Mode.typeArgumentPairs
    | ["--reader-swap"] => some Mode.readerSwap
    | ["--generic-reader"] => some Mode.genericReader
    | ["--guarded-price"] => some Mode.guardedPrice
    | ["--piecewise"] => some Mode.piecewise
    | ["--arithmetic"] => some Mode.arithmetic
    | ["--call-shape"] => some Mode.callShape
    | ["--binding-edit"] => some Mode.bindingEdit
    | ["--origins"] => some Mode.origins
    | ["--origin-edit"] => some Mode.originEdit
    | ["--array"] => some Mode.genericArray
    | ["--tuple-edit"] => some Mode.tupleEdit
    | ["--tuple"] => some Mode.tuple
    | ["--scalar"] => some Mode.scalar
    | ["--observe"] => some Mode.observe
    | ["--enum"] => some Mode.enumWrite
    | ["--method"] => some Mode.method
    | ["--static-call"] => some Mode.staticCall
    | ["--static-edit"] => some Mode.staticEdit
    | _ => none
  let some mode := mode? | do
    IO.eprintln "Usage: rbs-check [--keyword-update | --constructed-reader | --keyword-readers | --swap-sites | --type-argument-pairs | --reader-swap | --generic-reader | --guarded-price | --piecewise | --arithmetic | --call-shape | --binding-edit | --array | --tuple-edit | --origins | --origin-edit | --tuple | --scalar | --observe | --enum | --method | --static-call | --static-edit]"
    return 2
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (runLine mode line).compress
    stdout.flush
  return 0
