/-! Projection of the block overload of Array#map.
Receiver and method parameters are distinct, and the supplied types
are already resolved in the caller's environment. -/
namespace Rbs.MapSpecialization

inductive TypeExpr where
  | named (name : String)
  | generic (name : String) (argument : TypeExpr)
  deriving DecidableEq

structure Contract where
  blockArgument : TypeExpr
  blockResult : TypeExpr
  result : TypeExpr
  deriving DecidableEq

def specialize (receiverElement explicitArgument : TypeExpr) : Contract :=
  ⟨receiverElement, explicitArgument, .generic "::Array" explicitArgument⟩

theorem contract_iff (beforeReceiver beforeArgument afterReceiver afterArgument : TypeExpr) :
    specialize beforeReceiver beforeArgument = specialize afterReceiver afterArgument ↔
      beforeReceiver = afterReceiver ∧ beforeArgument = afterArgument := by
  constructor
  · intro equal
    exact ⟨congrArg Contract.blockArgument equal, congrArg Contract.blockResult equal⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem same_result (beforeReceiver afterReceiver explicitArgument : TypeExpr) :
    (specialize beforeReceiver explicitArgument).result =
      (specialize afterReceiver explicitArgument).result := rfl

theorem different_block_argument (beforeReceiver afterReceiver explicitArgument : TypeExpr)
    (different : beforeReceiver ≠ afterReceiver) :
    (specialize beforeReceiver explicitArgument).blockArgument ≠
      (specialize afterReceiver explicitArgument).blockArgument := different

private def reference := specialize (.generic "::Range" (.named "::Integer")) (.named "::String")
private def alternate := specialize (.named "::Integer") (.named "::String")

example : reference.result = alternate.result := by decide
example : reference.blockArgument ≠ alternate.blockArgument := by decide

end Rbs.MapSpecialization
