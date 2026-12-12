import Rbs.BoundRename

open Rbs.BoundRename

private def original : Ref := ⟨[("A", .methodParam 0), ("A", .classParam 0)], [], "A"⟩
private def captured : Ref := ⟨[("A", .classParam 0), ("A@1", .methodParam 0)], [], "A"⟩

example : original.name = captured.name ∧ check original captured = false := by decide +kernel
example : check original { captured with name := "A@1" } = true := by decide +kernel
example : check original { original with scope := [] } = false := by decide +kernel
example : check original { original with wrappers := [.array] } = false := by decide +kernel

-- Giving both slots the same value hides the capture in that one observation.
example : interpret original (fun _ => 7) (fun _ x => x) =
    interpret captured (fun _ => 7) (fun _ x => x) := by decide +kernel
example : interpret original id Prod.mk ≠ interpret captured id Prod.mk := by decide +kernel
