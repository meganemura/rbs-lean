/-! The body mismatch names the method body and the declared return.
It is the same text for both comments, so it is not the call's printed
return. Reading the body's `::Symbol` as the `String` comment's call
return keeps the role value and loses the measurement. -/
namespace Rbs.TypeArgumentMismatch

structure Message where
  body : String
  declared : String
  deriving DecidableEq, Repr

def shared : Message := ⟨"::Symbol", "T"⟩

def stringReturn : String := "::String"

def symbolReturn : String := "::Symbol"

def roleValue : String := "same"

theorem declared_is_parameter : shared.declared = "T" := rfl

theorem body_matches_symbol_return : shared.body = symbolReturn := rfl

theorem body_is_not_string_return : shared.body ≠ stringReturn := by
  decide

theorem one_message_two_returns (body left right : String) (diff : left ≠ right) :
    ¬ (body = left ∧ body = right) := by
  intro both
  exact diff (both.1.symm.trans both.2)

inductive Verdict where
  | kept
  | role
  | returned
  deriving DecidableEq, Repr

/-- `printed` is the call's return. `claimed` is a type read from the message. -/
def judge (printed role claimed claimedRole : String) : Verdict :=
  if role != claimedRole then
    .role
  else if printed != claimed then
    .returned
  else
    .kept

theorem reading_body_as_return (printed role body : String) (diff : (printed != body) = true) :
    judge printed role body role = .returned := by
  simp [judge, diff]

theorem string_call_is_not_the_body :
    judge stringReturn roleValue shared.body roleValue = .returned := by
  decide

theorem symbol_call_matches_the_body :
    judge symbolReturn roleValue shared.body roleValue = .kept := by
  decide

end Rbs.TypeArgumentMismatch
