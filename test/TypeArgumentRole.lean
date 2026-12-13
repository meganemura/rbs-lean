import Rbs.TypeArgumentRole

open Rbs.TypeArgumentRole Rbs.TypeArgumentInventory

example : ¬ (["pick", "pick"]).Nodup :=
  duplicate_method "pick"

example : judge roleCalls roleCalls roleLinks roleRows roleRows = .preserved :=
  roles_preserved

example : judge roleCalls roleCalls methodLinks roleRows roleRows = .coverage :=
  method_name_only

example : judge roleCalls roleCalls roleLinks roleRows copiedRows =
    .different "inner" "inner" (some ["String"]) (some ["Symbol"]) :=
  copied_arguments
