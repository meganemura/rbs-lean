import Rbs.KeywordReaders

open Rbs.KeywordReaders

private def entry : Constructor :=
  ⟨["name", "decl", "context"], [("@name", "name"), ("@decl", "decl"), ("@context", "context")],
    ["name", "context", "decl"]⟩

private def changed := { entry with writes :=
  [("@name", "decl"), ("@decl", "decl"), ("@context", "context")] }

example : Routed entry := (sources_iff _).mp (by decide +kernel)
example : ¬Routed changed := by rw [← sources_iff]; decide +kernel

example : construct changed ["context", "name", "decl"] id = some ["decl", "context", "decl"] :=
  by decide +kernel

example : construct changed entry.parameters (fun _ => 42) =
    construct entry entry.parameters (fun _ => 42) := by decide +kernel
