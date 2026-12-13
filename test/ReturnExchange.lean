import Rbs.ReturnExchange

open Rbs.ReturnExchange

example : follows stringSite = true := follows_string

example : follows symbolSite = true := follows_symbol

example : follows { stringSite with printed := symbolSite.printed } = false :=
  exchange_moves stringSite symbolSite follows_string follows_symbol (by decide)

example : before = extracted := extract_keeps

example : before.ruby = exchanged.ruby ∧ before.events = exchanged.events :=
  exchange_keeps_runtime

example : before.printed ≠ exchanged.printed := exchange_moves_print
