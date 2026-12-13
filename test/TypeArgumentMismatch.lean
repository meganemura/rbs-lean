import Rbs.TypeArgumentMismatch

open Rbs.TypeArgumentMismatch

example : shared.declared = "T" :=
  declared_is_parameter

example : shared.body = symbolReturn ∧ shared.body ≠ stringReturn :=
  And.intro body_matches_symbol_return body_is_not_string_return

example : judge stringReturn roleValue shared.body roleValue = .returned :=
  string_call_is_not_the_body

example : judge symbolReturn roleValue shared.body roleValue = .kept :=
  symbol_call_matches_the_body
