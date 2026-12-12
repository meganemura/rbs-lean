import Std

/-!
A single variable occurrence under a list of type constructors.
Scopes are supplied in lookup order. A method parameter and a class
parameter with the same printed name remain distinct slots.
-/
namespace Rbs.BoundRename

inductive Slot where
  | classParam (index : Nat)
  | methodParam (index : Nat)
  deriving DecidableEq

inductive Wrapper where
  | array
  | optional
  deriving DecidableEq

structure Ref where
  scope : List (String × Slot)
  wrappers : List Wrapper
  name : String

def Ref.slot (r : Ref) := r.scope.lookup r.name

def check (a b : Ref) : Bool :=
  a.slot.isSome && decide (a.slot = b.slot ∧ a.wrappers = b.wrappers)

def interpret (r : Ref) (args : Slot → α) (wrap : List Wrapper → α → β) : Option β :=
  r.slot.map fun i => wrap r.wrappers (args i)

/-- Equal spelling is neither required nor sufficient. Successful agreement
for all type arguments and all interpretations of the enclosing syntax is
equivalent to the slot and enclosing constructors being preserved. -/
theorem check_iff (a b : Ref) :
    check a b = true ↔
      ∀ (α β : Type) (args : Slot → α) (wrap : List Wrapper → α → β),
        ∃ result, interpret a args wrap = some result ∧ interpret b args wrap = some result := by
  constructor
  · intro h α β args wrap
    obtain ⟨existsSlot, same, sameWrap⟩ := show
        a.slot.isSome = true ∧ a.slot = b.slot ∧ a.wrappers = b.wrappers by simpa [check] using h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp existsSlot
    exact ⟨wrap a.wrappers (args s), by simp [interpret, hs], by simp [interpret, ← same, ← sameWrap, hs]⟩
  · intro h
    obtain ⟨result, ha, hb⟩ := h Slot (List Wrapper × Slot) id Prod.mk
    cases sa : a.slot <;> cases sb : b.slot <;> simp [interpret, sa, sb] at ha hb
    simp [check, sa, sb]
    exact ⟨(Prod.mk.inj (ha.trans hb.symm)).2, (Prod.mk.inj (ha.trans hb.symm)).1⟩

/-- Under equal constructor contexts, updating the leaf from the root
succeeds exactly when the destination name resolves to the original slot. -/
theorem renamed_iff (a : Ref) (i : Slot) (scope : List (String × Slot)) (name : String)
    (bound : a.slot = some i) :
    check a { a with scope, name } = true ↔ scope.lookup name = some i := by
  simp [check, bound]
  exact eq_comm

end Rbs.BoundRename
