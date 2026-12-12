import Rbs.Alignment

open Rbs

private def token : Record := ⟨true, false, .literal (.string "fixed")⟩
private def pending := ScalarExpr.Expr.literal (.string "pending")
private def paid := ScalarExpr.Expr.literal (.string "paid")
private def statuses : Record := ⟨true, false, .union pending paid⟩
private def narrowed : Record := ⟨true, false, pending⟩

-- The first source sample passes. The other branch must supply the witness.
example : Accepts narrowed statuses.sample := by decide
example : failures statuses narrowed = [.scalarType] := by rfl
example : Reason.scalarType.witness statuses narrowed = .string "paid" := by rfl
example : checkSpec narrowed statuses = true := by rfl
example : checkSpec statuses { statuses with scalar := .union paid pending } = true := by rfl

-- Both presence flags vary independently of the scalar test.
private def optionalStatus : Record := { statuses with required := false }
private def nullable : Record := { statuses with nullable := true }
example : failures optionalStatus statuses = [.missingKey] := by rfl
example : failures nullable statuses = [.nilValue] := by rfl
example : failures { optionalStatus with nullable := true } narrowed =
    [.missingKey, .nilValue, .scalarType] := by rfl

private def src : Alignment.Fields := Std.TreeMap.ofList [("status", optionalStatus), ("tag", token)]
private def dst : Alignment.Fields := src.insert "status" statuses
private def absent : Multi.Failure := ⟨⟨"status", optionalStatus, statuses⟩, .missingKey⟩

-- The entire record is needed to replay a witness at a method boundary.
example : Alignment.verdict src dst = some [absent] := by rfl
example : absent.witness (Alignment.sample src) "status" = .missing := by rfl
example : absent.witness (Alignment.sample src) "tag" = .string "fixed" := by rfl

-- A finite collection of literals that covers both legacy samples still
-- cannot be substituted for an unrestricted integer field at the target.
private def mixed : Record := ⟨true, false, .union (.literal (.integer 0)) (.literal (.string "s"))⟩
private def number : Record := ⟨true, false, .integer⟩
example : Reason.scalarType.witness number mixed = .integer 1 := by rfl
