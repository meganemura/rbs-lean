import Rbs.TypeArgumentOccurrence

/-! `[T] (Symbol) -> T` puts `T` in the return and not in the argument.
Substituting a comment for `T` changes the return and leaves the
argument. Keeping one comment's return for the other, while the role
value stays, is not the measurement. -/
namespace Rbs.TypeArgumentInstantiation

open Rbs.TypeArgumentOccurrence

def returnsParam : MethodType :=
  ⟨["T"], [.const "Symbol"], .param "T"⟩

theorem return_follows_comment (comment : String) :
    subst "T" comment returnsParam.returnType = .const comment := by
  simp [returnsParam, subst]

theorem argument_ignores_comment (comment : String) :
    returnsParam.arguments.map (subst "T" comment) = returnsParam.arguments := by
  exact map_subst_absent _ _ _ (by decide)

theorem comments_split_return (left right : String) (diff : left ≠ right) :
    subst "T" left returnsParam.returnType ≠ subst "T" right returnsParam.returnType := by
  intro same
  rw [return_follows_comment left, return_follows_comment right] at same
  cases same
  exact diff rfl

inductive Verdict where
  | kept
  | role
  | returned
  deriving DecidableEq, Repr

/-- The printed return and the role value. -/
def judge (returnType role gotReturn gotRole : String) : Verdict :=
  if role != gotRole then
    .role
  else if returnType != gotReturn then
    .returned
  else
    .kept

theorem kept_other_return (shown other role : String) (diff : (shown != other) = true) :
    judge shown role other role = .returned := by
  simp [judge, diff]

def stringReturn : String := "::String"

def symbolReturn : String := "::Symbol"

def roleValue : String := "same"

theorem string_not_symbol :
    judge stringReturn roleValue symbolReturn roleValue = .returned := by
  decide

theorem symbol_not_string :
    judge symbolReturn roleValue stringReturn roleValue = .returned := by
  decide

end Rbs.TypeArgumentInstantiation
