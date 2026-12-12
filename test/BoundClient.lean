import Rbs.BoundClient

open Rbs.BoundClient

example : run .first false false = .firstFailed ∧
    run .second false false = .secondFailed ∧
    run .direct false false = .consumerFailed := by decide +kernel

example : delivered (run .second true false) = false ∧
    delivered (run .direct true false) = true := by decide +kernel

example : run .first false true = .firstFailed ∧
    run .second false true = .ok ∧ run .direct false true = .ok := by decide +kernel

example : result (run .second true false) "A" = result (run .direct true false) "A" :=
  same_result _ _ _
