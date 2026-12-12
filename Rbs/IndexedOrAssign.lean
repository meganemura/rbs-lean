/-! A small operational model of indexed short-circuit assignment.
    State can include both mutable data and any effects to observe. -/
namespace Rbs.IndexedOrAssign

abbrev Run (σ ε α : Type) := σ → Except ε α × σ

def pureValue (value : α) : Run σ ε α := fun s => (.ok value, s)

def followedBy (first : Run σ ε α) (next : α → Run σ ε β) : Run σ ε β := fun s =>
  match first s with
  | (.ok value, afterFirst) => next value afterFirst
  | (.error err, afterFirst) => (.error err, afterFirst)

structure Operations (σ ε ρ α : Type) (ι : Type := Nat) where
  receiver : Run σ ε ρ
  index : Run σ ε ι
  read : ρ → ι → Run σ ε α
  truthy : α → Bool
  rhs : Run σ ε α
  write : ρ → ι → α → Run σ ε Unit

/-- Evaluate the address once. The read and optional write share it. -/
def original (op : Operations σ ε ρ α ι) : Run σ ε α := fun s =>
  match op.receiver s with
  | (.error err, remaining) => (.error err, remaining)
  | (.ok receiver, afterReceiver) =>
    match op.index afterReceiver with
    | (.error err, remaining) => (.error err, remaining)
    | (.ok index, afterIndex) =>
      match op.read receiver index afterIndex with
      | (.error err, remaining) => (.error err, remaining)
      | (.ok old, afterRead) =>
        if op.truthy old then (.ok old, afterRead)
        else
          match op.rhs afterRead with
          | (.error err, remaining) => (.error err, remaining)
          | (.ok value, afterRhs) =>
            match op.write receiver index value afterRhs with
            | (.error err, remaining) => (.error err, remaining)
            | (.ok (), afterWrite) => (.ok value, afterWrite)

def assignment (op : Operations σ ε ρ α ι) (receiver : ρ) (index : ι) : Run σ ε α :=
  followedBy op.rhs fun value =>
    followedBy (op.write receiver index value) fun () => pureValue value

/-- The expansion stores the receiver and index in fresh locals. -/
def cached (op : Operations σ ε ρ α ι) : Run σ ε α :=
  followedBy op.receiver fun receiver =>
    followedBy op.index fun index =>
      followedBy (op.read receiver index) fun old =>
        if op.truthy old then pureValue old else assignment op receiver index

/-- This expansion evaluates the original address expressions again. -/
def repeated (op : Operations σ ε ρ α ι) : Run σ ε α :=
  followedBy op.receiver fun receiver =>
    followedBy op.index fun index =>
      followedBy (op.read receiver index) fun old =>
        if op.truthy old then pureValue old
        else followedBy op.receiver fun newReceiver =>
          followedBy op.index (assignment op newReceiver)

theorem cached_preserves (op : Operations σ ε ρ α ι) (s : σ) :
    cached op s = original op s := by
  unfold cached original followedBy assignment pureValue
  rcases hr : op.receiver s with ⟨receiver, afterReceiver⟩
  cases receiver with
  | error => rfl
  | ok receiver =>
    rcases hi : op.index afterReceiver with ⟨index, afterIndex⟩
    cases index with
    | error => simp [hi]
    | ok index =>
      rcases rd : op.read receiver index afterIndex with ⟨old, afterRead⟩
      cases old with
      | error => simp [hi, rd]
      | ok old =>
        cases truth : op.truthy old with
        | true => simp [hi, rd, truth]
        | false =>
          rcases rhs : op.rhs afterRead with ⟨value, afterRhs⟩
          cases value with
          | error => simp [hi, rd, truth, followedBy, rhs]
          | ok value =>
            rcases hw : op.write receiver index value afterRhs with ⟨result, afterWrite⟩
            cases result with
            | error => simp [hi, rd, truth, followedBy, rhs, hw]
            | ok result =>
              cases result
              simp [hi, rd, truth, followedBy, rhs, hw]

/-- A subsequent operation receives the same assignment result and state,
    or is skipped after the same exception. -/
theorem continued_preserves (op : Operations σ ε ρ α ι) (next : α → Run σ ε β) (s : σ) :
    followedBy (cached op) next s = followedBy (original op) next s := by
  simp only [followedBy, cached_preserves]

end Rbs.IndexedOrAssign
