import Rbs.OriginEdit

open Rbs.OriginEdit

private def ps := ["choice", "sink", "other"]
private instance : NeZero ps.length := ⟨by decide⟩
private def capture : Program := ⟨[("saved", "sink"), ("sink", "other")], ["saved", "choice"]⟩
private def stale : Program := ⟨[("sink", "other")], ["sink", "choice"]⟩
private def direct : Program := ⟨[], ["sink", "choice"]⟩
private def missing : Program := ⟨[], ["saved", "choice"]⟩

example : check ps capture stale = .changed [1, 0] [2, 0] := by decide
example : check ps missing missing = .unbound := by decide
example : Preserves ps capture direct := (preserved_iff ..).mp ⟨[1, 0], by decide⟩
example (args : Fin ps.length → α) :
    Rbs.Origins.execute ps capture.copies capture.reads args =
      Rbs.Origins.execute ps stale.copies stale.reads args ↔ args 1 = args 2 := by
  have h : check ps capture stale = .changed [1, 0] [2, 0] := by decide
  simp [shared_inputs h]
