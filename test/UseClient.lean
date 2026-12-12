import Rbs.UseClient

open Rbs Reader UseMap UseClient

private def before : Snapshot :=
  ⟨[[("Gone", ["Lib", "Gone"])]], some ["Gone"], [["Lib", "Gone"], ["Gone"]], false⟩
private def after : Snapshot := { before with groups := [[]], known := [["Gone"]] }
private def integer : Domain := ⟨false, .integer⟩
private def text : Domain := ⟨false, .string⟩
private def wide : Domain := ⟨true, .union .integer .string⟩
private def lookup (global : Domain) : Lookup
  | ["Lib", "Gone"] => some integer
  | ["Gone"] => some global
  | _ => none

-- A changed owner can keep the same result contract.
example : acceptable before after "Gone" [] = false ∧
    UseClient.check before "Gone" (lookup integer) (includesNil integer) = true ∧
    UseClient.check after "Gone" (lookup integer) (includesNil integer) = true := by decide +kernel

-- One old consumer fails, but a wider one survives.
example : UseClient.check before "Gone" (lookup text) (includesNil integer) = true ∧
    UseClient.check after "Gone" (lookup text) (includesNil integer) = false ∧
    UseClient.check after "Gone" (lookup text) wide = true := by decide +kernel

-- Even the old expression can return nil. Missing method information is a
-- separate failure and cannot be repaired by widening the result.
example : UseClient.check before "Gone" (lookup integer) integer = false ∧
    UseClient.check before "Gone" (fun _ => none) wide = false := by decide +kernel
