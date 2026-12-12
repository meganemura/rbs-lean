import Rbs.SafeNavigation

open Rbs.IndexedOrAssign Rbs.SafeNavigation

namespace SafeNavigationExample

def skipped : Send Nat String Bool Unit Bool where
  receiver := fun count => (.ok none, count + 1)
  argument := pureValue ()
  call := fun value _ => pureValue value

example : QuietOnNil skipped := by
  intro initial after h
  cases h
  exact ⟨(), rfl⟩

def raises : Send Nat String Bool Unit Bool :=
  { skipped with argument := fun count => (.error "ran", count) }

example : guarded raises 0 = (.ok none, 1) := rfl
example : eager raises 0 = (.error "ran", 1) := rfl

def changesState : Send Nat String Bool Unit Bool :=
  { skipped with argument := fun count => (.ok (), count + 1) }

example : guarded changesState 0 = (.ok none, 1) := rfl
example : eager changesState 0 = (.ok none, 2) := rfl

def falseReceiver : Send Nat String Bool Unit Bool :=
  { changesState with receiver := pureValue (some false) }

example : guarded falseReceiver 0 = (.ok (some false), 1) := rfl
example : eager falseReceiver 0 = (.ok (some false), 1) := rfl

example : ¬ (∀ s, eager changesState s = guarded changesState s) := by
  have increases : ∀ (before : Nat) (value : Unit) after,
      changesState.argument before = (.ok value, after) → before < after := by
    intro before value after h
    cases h
    exact Nat.lt_succ_self _
  intro same
  exact (allocation_eager_iff changesState id increases).mp same 0 1 rfl

def newIdentity : Run Nat String Nat := fun ordinal => (.ok ordinal, ordinal + 1)

example : (observeAlias (allocatePair newIdentity) 0).1 ≠
    (observeAlias (sharePair newIdentity) 0).1 :=
  sharing_changes_identity newIdentity (s := 0) (t := 1) (u := 2)
    (first := 0) (second := 1) rfl rfl (by decide)

end SafeNavigationExample
