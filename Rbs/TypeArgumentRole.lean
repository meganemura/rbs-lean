import Rbs.TypeArgumentInventory

/-! Two calls of one method are not one site. The role symbol on each
call is the identity. A pairing that only names the method drops those
roles. Copying one role's type arguments onto the other keeps the calls
and changes the arguments. -/

namespace Rbs.TypeArgumentRole

open Rbs.TypeArgumentInventory

/-- Repeating one method name does not give two distinct sites. -/
theorem duplicate_method (method : String) : ¬ ([method, method]).Nodup := by
  simp [List.nodup_cons]

/-- Every paired name is the method, so a role that is not that method is dropped. -/
theorem method_name_drops_role (beforeCalls afterCalls : List String) (links : List Link)
    (before after : List Row) (role method : String)
    (made : role ∈ afterCalls) (distinct : role ≠ method)
    (onlyMethod : ∀ name ∈ rights links, name = method) :
    judge beforeCalls afterCalls links before after = .coverage := by
  refine dropped_call beforeCalls afterCalls links before after role made ?_
  intro named
  exact distinct (onlyMethod role named)

def roleCalls : List String := ["outer", "inner"]

def roleLinks : List Link := [("outer", "outer"), ("inner", "inner")]

def roleRows : List Row := [("outer", some ["Symbol"]), ("inner", some ["String"])]

def copiedRows : List Row := [("outer", some ["Symbol"]), ("inner", some ["Symbol"])]

def methodLinks : List Link := [("pick", "pick")]

theorem roles_preserved :
    judge roleCalls roleCalls roleLinks roleRows roleRows = .preserved := by
  decide

theorem method_name_only :
    judge roleCalls roleCalls methodLinks roleRows roleRows = .coverage := by
  decide

theorem copied_arguments :
    judge roleCalls roleCalls roleLinks roleRows copiedRows =
      .different "inner" "inner" (some ["String"]) (some ["Symbol"]) := by
  decide

end Rbs.TypeArgumentRole
