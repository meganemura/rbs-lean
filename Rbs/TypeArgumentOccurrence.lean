/-! `[T] (Symbol, ?Symbol?) -> Symbol` does not put `T` in an argument
or the return. Substituting a comment for `T` leaves those types
alone, so exchanging comments cannot change them. An inventory that
keeps the role value and changes a printed type is not that measurement. -/
namespace Rbs.TypeArgumentOccurrence

inductive TypeExpr where
  | param (name : String)
  | const (name : String)
  | optional (inner : TypeExpr)
  deriving DecidableEq, Repr

def occurs (name : String) : TypeExpr → Bool
  | .param n => n == name
  | .const _ => false
  | .optional inner => occurs name inner

def subst (name replacement : String) : TypeExpr → TypeExpr
  | .param n => if n == name then .const replacement else .param n
  | .const n => .const n
  | .optional inner => .optional (subst name replacement inner)

theorem subst_absent (name : String) (ty : TypeExpr) (replacement : String)
    (absent : occurs name ty = false) : subst name replacement ty = ty := by
  induction ty with
  | param n =>
    simp only [occurs] at absent
    simp [subst, absent]
  | const _ =>
    rfl
  | optional inner ih =>
    simp only [occurs] at absent
    simp [subst, ih absent]

theorem map_subst_absent (name : String) (types : List TypeExpr) (replacement : String)
    (absent : types.all (fun ty => !occurs name ty) = true) :
    types.map (subst name replacement) = types := by
  induction types with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at absent
    have headAbsent : occurs name head = false := by
      simpa [Bool.not_eq_true'] using absent.1
    simp [subst_absent _ _ _ headAbsent, ih absent.2]

structure MethodType where
  params : List String
  arguments : List TypeExpr
  returnType : TypeExpr
  deriving DecidableEq, Repr

def pick : MethodType :=
  ⟨["T"], [.const "Symbol", .optional (.const "Symbol")], .const "Symbol"⟩

theorem arguments_ignore_comment (comment : String) :
    pick.arguments.map (subst "T" comment) = pick.arguments := by
  exact map_subst_absent _ _ _ (by decide)

theorem return_ignores_comment (comment : String) :
    subst "T" comment pick.returnType = pick.returnType := by
  exact subst_absent _ _ _ (by decide)

theorem exchange_keeps_arguments (left right : String) :
    pick.arguments.map (subst "T" left) = pick.arguments.map (subst "T" right) := by
  rw [arguments_ignore_comment left, arguments_ignore_comment right]

theorem exchange_keeps_return (left right : String) :
    subst "T" left pick.returnType = subst "T" right pick.returnType := by
  rw [return_ignores_comment left, return_ignores_comment right]

inductive Verdict where
  | kept
  | role
  | argument
  | returned
  deriving DecidableEq, Repr

/-- The printed argument type, the printed return, and the role value. -/
def judge (argumentType returnType role gotArgument gotReturn gotRole : String) : Verdict :=
  if role != gotRole then
    .role
  else if argumentType != gotArgument then
    .argument
  else if returnType != gotReturn then
    .returned
  else
    .kept

def argumentType : String := "::Symbol"

def returnType : String := "::Symbol"

def roleValue : String := "same"

theorem changed_argument :
    judge argumentType returnType roleValue "String" returnType roleValue = .argument := by
  decide

theorem changed_return :
    judge argumentType returnType roleValue argumentType "String" roleValue = .returned := by
  decide

theorem printed_kept :
    judge argumentType returnType roleValue argumentType returnType roleValue = .kept := by
  decide

end Rbs.TypeArgumentOccurrence
