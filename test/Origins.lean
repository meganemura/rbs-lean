import Rbs.Origins

open Rbs.Origins

private def args := ["first", "other"]
private instance : NeZero args.length := ⟨by decide⟩
private def save : Copy := ("saved", "first")
private def rebind : Copy := ("first", "other")

example : positions args [save, rebind] ["saved", "first"] = some [0, 1] := by decide
example : positions args [rebind, save] ["saved", "first"] = some [1, 1] := by decide
example : positions args [("unused", "missing")] ["first"] = none := by decide
example : positions args [("other", "other")] ["saved"] = none := by decide

example (values : Fin args.length → α) :
    execute args [save, rebind] ["saved", "first"] values = some [values 0, values 1] :=
  (positions_iff args [save, rebind] ["saved", "first"] [0, 1]).mp (by decide) α values
