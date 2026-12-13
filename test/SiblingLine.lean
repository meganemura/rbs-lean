import Rbs.SiblingLine

open Rbs.SiblingLine

example : judge 5 6 7 7 = .shifted := move_shifts

example : judge 5 4 7 7 = .shifted := inline_shifts

example : judge 5 5 7 7 = .kept := same_line

example : judge 5 6 7 7 = .shifted := changed_line 5 6 7 (by decide)

example : 5 + 1 = 6 := move_delta

example : 5 - 1 = 4 := inline_delta
