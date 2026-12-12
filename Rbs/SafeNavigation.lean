import Rbs.IndexedOrAssign

/-! Observations of an argument that runs across a nil guard. -/
namespace Rbs.SafeNavigation
open IndexedOrAssign (Run followedBy pureValue)

structure Send (σ ε ρ α β : Type) where
  receiver : Run σ ε (Option ρ)
  argument : Run σ ε α
  call : ρ → α → Run σ ε β

def guarded (op : Send σ ε ρ α β) : Run σ ε (Option β) :=
  followedBy op.receiver fun receiver =>
    match receiver with
    | none => pureValue none
    | some value => followedBy op.argument fun arg =>
      followedBy (op.call value arg) fun result => pureValue (some result)

/-- This rewrite saves the receiver first but still evaluates the
    argument before it checks for nil. -/
def eager (op : Send σ ε ρ α β) : Run σ ε (Option β) :=
  followedBy op.receiver fun receiver =>
    followedBy op.argument fun arg =>
      match receiver with
      | none => pureValue none
      | some value => followedBy (op.call value arg) fun result => pureValue (some result)

def bindArgument (op : Send σ ε ρ α β) (lookup : α → α) : Run σ ε (Option β) :=
  followedBy op.receiver fun receiver =>
    match receiver with
    | none => pureValue none
    | some value => followedBy op.argument fun arg =>
      followedBy (op.call value (lookup arg)) fun result => pureValue (some result)

/-- An assignment and read of the same fresh local inside the guard
    retains the argument value and its conditional evaluation. -/
theorem binding_inside_preserves (op : Send σ ε ρ α β) (lookup : α → α)
    (same : ∀ value, lookup value = value) (s : σ) :
    bindArgument op lookup s = guarded op s := by
  simp [bindArgument, guarded, same]

def withDefault (receiver : Run σ ε (Option ρ)) (argument : Run σ ε α)
    (invoke : ρ → α → δ → Run σ ε β) (fallback : δ) :
    Run σ ε (Option β) :=
  guarded {
    receiver, argument
    call := fun target arg => invoke target arg fallback
  }

/-- Moving a constant value before the call is invisible even if an
    earlier argument raises or the receiver is nil. -/
theorem literal_default_preserves (receiver : Run σ ε (Option ρ)) (argument : Run σ ε α)
    (invoke : ρ → α → δ → Run σ ε β) (fallback : δ)
    (precompute : Run σ ε δ) (isLiteral : ∀ s, precompute s = (.ok fallback, s)) (s : σ) :
    followedBy precompute (withDefault receiver argument invoke) s =
      withDefault receiver argument invoke fallback s := by
  simp [followedBy, isLiteral]

def QuietOnNil (op : Send σ ε ρ α β) : Prop :=
  ∀ initial afterReceiver, op.receiver initial = (.ok none, afterReceiver) →
    ∃ arg, op.argument afterReceiver = (.ok arg, afterReceiver)

/-- Hoisting the argument over the guard is safe precisely when its
    extra execution can neither raise nor change observable state. -/
theorem eager_iff (op : Send σ ε ρ α β) :
    (∀ s, eager op s = guarded op s) ↔ QuietOnNil op := by
  constructor
  · intro preserves initial afterReceiver nilReceiver
    have same := preserves initial
    cases arg : op.argument afterReceiver with
    | mk result afterArg =>
      cases result with
      | error err => simp [eager, guarded, followedBy, pureValue, nilReceiver, arg] at same
      | ok value =>
        have stateEq : afterArg = afterReceiver := by
          simpa [eager, guarded, followedBy, pureValue, nilReceiver, arg] using same
        exact ⟨value, by rw [stateEq]⟩
  · intro quiet initial
    cases recv : op.receiver initial with
    | mk result afterReceiver =>
      cases result with
      | error err => simp [eager, guarded, followedBy, recv]
      | ok found =>
        cases found with
        | some value => simp [eager, guarded, followedBy, recv]
        | none =>
          obtain ⟨arg, step⟩ := quiet initial afterReceiver recv
          simp [eager, guarded, followedBy, pureValue, recv, step]

/-- If evaluating a fresh value increases an observable counter,
    eager evaluation is permitted exactly when nil is unreachable. -/
theorem allocation_eager_iff (op : Send σ ε ρ α β) (allocated : σ → Nat)
    (increases : ∀ before value after, op.argument before = (.ok value, after) →
      allocated before < allocated after) :
    (∀ s, eager op s = guarded op s) ↔
      ∀ initial afterReceiver, op.receiver initial ≠ (.ok none, afterReceiver) := by
  rw [eager_iff]
  constructor
  · intro quiet initial afterReceiver nilReceiver
    obtain ⟨arg, unchanged⟩ := quiet initial afterReceiver nilReceiver
    exact (Nat.lt_irrefl _) (increases _ arg _ unchanged)
  · intro live initial afterReceiver nilReceiver
    exact False.elim (live initial afterReceiver nilReceiver)

def allocatePair (allocate : Run σ ε α) : Run σ ε (α × α) :=
  followedBy allocate fun first =>
    followedBy allocate fun second => pureValue (first, second)

def sharePair (allocate : Run σ ε α) : Run σ ε (α × α) :=
  followedBy allocate fun value => pureValue (value, value)

def observeAlias [DecidableEq α] (pair : Run σ ε (α × α)) : Run σ ε Bool :=
  followedBy pair fun (first, second) => pureValue (decide (first = second))

/-- If successful allocations produce distinct identity tokens, an
    identity-only consumer distinguishes reuse even without observing
    allocation counts. -/
theorem sharing_changes_identity [DecidableEq α] (allocate : Run σ ε α)
    {s t u : σ} {first second : α}
    (one : allocate s = (.ok first, t)) (two : allocate t = (.ok second, u))
    (different : first ≠ second) :
    (observeAlias (allocatePair allocate) s).1 ≠ (observeAlias (sharePair allocate) s).1 := by
  simp [observeAlias, allocatePair, sharePair, followedBy, pureValue, one, two, different]

def sharedLiteral (receiver : Run σ ε (Option ρ)) (literal : Run σ ε α)
    (invoke : ρ → (α × α) → Run σ ε β) : Run σ ε (Option β) :=
  followedBy literal fun value =>
    guarded { receiver, argument := pureValue (value, value), call := invoke }

def repeatedLiteral (receiver : Run σ ε (Option ρ)) (literal : Run σ ε α)
    (invoke : ρ → (α × α) → Run σ ε β) : Run σ ε (Option β) :=
  guarded { receiver, argument := allocatePair literal, call := invoke }

/-- Inlining two reads of an interned literal retains the pair's
    identity and the state seen by the receiver and the call. -/
theorem literal_sharing_preserves (receiver : Run σ ε (Option ρ)) (literal : Run σ ε α)
    (invoke : ρ → (α × α) → Run σ ε β) (value : α)
    (stable : ∀ s, literal s = (.ok value, s)) (s : σ) :
    sharedLiteral receiver literal invoke s = repeatedLiteral receiver literal invoke s := by
  have pair : allocatePair literal = (pureValue (value, value) : Run σ ε (α × α)) := by
    funext initial
    simp [allocatePair, followedBy, stable]
  simp [sharedLiteral, repeatedLiteral, followedBy, stable, pair]

/-- The block can be invoked any number of times by code that sees
    only its state transition. A stable literal can move into each
    invocation without changing that transition. -/
theorem literal_block_preserves (literal : Run σ ε α) (invoke : ρ → (α × α) → Run σ ε β)
    (driver : (Option ρ → Run σ ε (Option β)) → Run σ ε γ)
    (value : α) (stable : ∀ s, literal s = (.ok value, s)) (s : σ) :
    followedBy literal (fun shared =>
      driver fun receiver =>
        guarded { receiver := pureValue receiver, argument := pureValue (shared, shared), call := invoke })
      s =
    driver (fun receiver => repeatedLiteral (pureValue receiver) literal invoke) s := by
  have pair : allocatePair literal = (pureValue (value, value) : Run σ ε (α × α)) := by
    funext initial
    simp [allocatePair, followedBy, stable]
  simp [followedBy, stable, repeatedLiteral, pair]

def yieldSequence (callback : Option ρ → Run σ ε (Option β)) :
    List (Option ρ) → Run σ ε (Option β)
  | [] => pureValue none
  | [last] => callback last
  | first :: second :: rest => followedBy (callback first) fun _ =>
    yieldSequence callback (second :: rest)

/-- A helper consisting only of yields reads the callback through
    its transitions. The last yield supplies its return value. -/
theorem literal_yields_preserve (targets : List (Option ρ)) (literal : Run σ ε α)
    (invoke : ρ → (α × α) → Run σ ε β) (value : α)
    (stable : ∀ s, literal s = (.ok value, s)) (s : σ) :
    followedBy literal (fun shared =>
      yieldSequence
        (fun receiver =>
          guarded { receiver := pureValue receiver, argument := pureValue (shared, shared), call := invoke })
        targets)
      s =
    yieldSequence (fun receiver => repeatedLiteral (pureValue receiver) literal invoke) targets s :=
  literal_block_preserves literal invoke (fun callback => yieldSequence callback targets) value stable s

/-- Allocating the helper still runs once, and can raise or change
    state. A successful allocation supplies the same driver instance. -/
theorem literal_allocated_driver_preserves (literal : Run σ ε α) (allocate : Run σ ε κ)
    (invoke : ρ → (α × α) → Run σ ε β)
    (driver : κ → (Option ρ → Run σ ε (Option β)) → Run σ ε γ)
    (value : α) (stable : ∀ s, literal s = (.ok value, s)) (s : σ) :
    followedBy literal (fun shared =>
      followedBy allocate fun helper =>
        driver helper fun receiver =>
          guarded { receiver := pureValue receiver, argument := pureValue (shared, shared), call := invoke })
      s =
    followedBy allocate (fun helper =>
      driver helper fun receiver => repeatedLiteral (pureValue receiver) literal invoke) s := by
  simpa [followedBy, stable] using
    literal_block_preserves literal invoke (fun callback =>
      followedBy allocate fun helper => driver helper callback) value stable s

end Rbs.SafeNavigation
