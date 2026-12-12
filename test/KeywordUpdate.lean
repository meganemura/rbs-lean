import Rbs.KeywordUpdate
open Rbs.KeywordUpdate

private def update : Update := {
  ctor := ⟨["location"], [("@location", "location")], ["location"]⟩
  defaultKey := id
  forward := Forward.localVar
}

example : ∀ has, Correct update has := (extremes_iff _).mp (by decide +kernel)

example : run update (fun _ => true) ["location"] (fun _ => some 1) (fun _ => none) =
    some [none] := by decide +kernel

private def stale := { update with forward := Forward.oldRead }

example : run stale (fun _ => true) ["location"] (fun _ => some 1) (fun _ => none) =
    some [some 1] := by decide +kernel

example : Matches stale (fun _ => false) ∧ ¬Matches stale (fun _ => true) := by decide +kernel
