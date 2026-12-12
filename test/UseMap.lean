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
