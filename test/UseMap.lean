import Rbs.UseMap

open Rbs.UseMap

private def before : Snapshot :=
  ⟨[[("Gone", ["Lib", "Gone"])]], some ["Gone"], [["Lib", "Gone"], ["Gone"]], false⟩

private def noChild : Snapshot := { before with groups := [[]], known := [["Gone"]] }
private def stale : Snapshot := { before with known := [["Gone"]] }

example : selected before "Gone" = selected stale "Gone" := by decide +kernel
example : acceptable before stale "Gone" [] = false := by decide +kernel
example : acceptable stale stale "Gone" [] = false := by decide +kernel
example : target noChild "Gone" [] = some ["Gone"] := by decide +kernel
example : target { noChild with rejectEmpty := true } "Gone" [] = none := by decide +kernel
example : acceptable before noChild "Gone" [] = false := by decide +kernel

-- Complete paths matter, even if the imported class continues to exist.
example : acceptable { before with known := ["Lib", "Gone", "Inner"] :: before.known }
    before "Gone" ["Inner"] = false := by decide +kernel

-- Checking only the heads and explicit imports would be unsound if
-- existence had not already been checked at both endpoints.
example : afterChecks stale stale "Gone" [] = true ∧
    acceptable stale stale "Gone" [] = false := by decide +kernel

-- The effective reference can survive while an earlier explicit import
-- still refers to a deleted declaration.
private def shadowed : Snapshot := {
  groups := [[("Gone", ["Lib", "Gone"])], [("Gone", ["Lib", "Other"])]]
  fallback := some ["Gone"]
  known := [["Lib", "Gone"], ["Lib", "Other"], ["Gone"]]
  rejectEmpty := false
}

private def fewer : Snapshot := { shadowed with known := [["Lib", "Other"], ["Gone"]] }

example : acceptable shadowed fewer "Gone" [] = true ∧
    afterChecks shadowed fewer "Gone" [["Lib", "Gone"], ["Lib", "Other"]] = false :=
  by decide +kernel
