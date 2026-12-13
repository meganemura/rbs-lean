import Rbs.FrozenCallback

open Rbs.FrozenCallback

example : judge true = .kept :=
  frozen_is_not_restored

example : judge false = .restored :=
  open_array_restores
