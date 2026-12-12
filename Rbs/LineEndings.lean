import Rbs.SourcePosition

/-! A parser view collapses each CRLF pair to one character.
A token interval in that view can be lifted back to the original
character interval, with the original byte position computed separately. -/
namespace Rbs.LineEndings

inductive Chunk where
  | single (c : Char)
  | crlf
  deriving DecidableEq

def original : Chunk → List Char
  | .single c => [c]
  | .crlf => ['\r', '\n']

def normalized : Chunk → Char
  | .single c => c
  | .crlf => '\n'

def chunks : List Char → List Chunk
  | '\r' :: '\n' :: rest => .crlf :: chunks rest
  | c :: rest => .single c :: chunks rest
  | [] => []

def raw (xs : List Chunk) := xs.flatMap original

def cooked (xs : List Chunk) := xs.map normalized

def rawOffset (xs : List Chunk) (index : Nat) := (raw (xs.take index)).length

def slice (xs : List α) (offset width : Nat) := (xs.drop offset).take width

theorem raw_roundtrip (cs : List Char) : raw (chunks cs) = cs := by
  unfold raw
  fun_induction chunks cs
  all_goals simp [original, *]

private theorem drop_raw (xs : List Chunk) (index : Nat) :
    (raw xs).drop (rawOffset xs index) = raw (xs.drop index) := by
  have parts := congrArg raw (List.take_append_drop index xs)
  simp only [raw, List.flatMap_append] at parts
  change (raw xs).drop (raw (xs.take index)).length = raw (xs.drop index)
  unfold raw
  rw [← parts]
  simp

private theorem take_raw (xs : List Chunk) (count : Nat) :
    (raw xs).take (rawOffset xs count) = raw (xs.take count) := by
  have parts := congrArg raw (List.take_append_drop count xs)
  simp only [raw, List.flatMap_append] at parts
  change (raw xs).take (raw (xs.take count)).length = raw (xs.take count)
  unfold raw
  rw [← parts, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem lift_slice (xs : List Chunk) (first count : Nat) :
    slice (raw xs) (rawOffset xs first) (rawOffset xs (first + count) - rawOffset xs first) =
      raw (slice xs first count) := by
  have width : rawOffset xs (first + count) = rawOffset xs first + rawOffset (xs.drop first) count := by
    simp [rawOffset, raw, List.take_add]
  simp only [slice, width, Nat.add_sub_cancel_left, drop_raw, take_raw]

theorem normalized_slice (xs : List Chunk) (first count : Nat) :
    slice (cooked xs) first count = cooked (slice xs first count) := by
  simp [slice, cooked, List.map_take, List.map_drop]

def lift (xs : List Chunk) (first count : Nat) : Option (Nat × Nat) :=
  if first + count ≤ xs.length then
    some (rawOffset xs first, rawOffset xs (first + count) - rawOffset xs first)
  else none

theorem lifts_iff (xs : List Chunk) (first count : Nat) :
    (lift xs first count).isSome = true ↔ first + count ≤ xs.length := by
  simp [lift]

theorem lift_some (xs : List Chunk) (first count rawFirst rawCount : Nat)
    (found : lift xs first count = some (rawFirst, rawCount)) :
    first + count ≤ xs.length ∧ slice (raw xs) rawFirst rawCount = raw (slice xs first count) := by
  unfold lift at found
  split at found <;> rename_i fits
  · simp only [Option.some.injEq, Prod.mk.injEq] at found
    rw [← found.1, ← found.2]
    exact ⟨fits, lift_slice xs first count⟩
  · simp at found

def rawByteOffset (xs : List Chunk) (index : Nat) :=
  Rbs.SourcePosition.column .utf8 (raw (xs.take index))

theorem raw_byte_position (xs : List Chunk) (index : Nat) :
    Rbs.SourcePosition.decode .utf8 (raw xs) (rawByteOffset xs index) =
      some (rawOffset xs index) := by
  apply (Rbs.SourcePosition.decode_iff ..).mpr
  constructor
  · have count := congrArg List.length (take_raw xs index)
    rw [List.length_take] at count
    change min (rawOffset xs index) (raw xs).length = rawOffset xs index at count
    rw [← count]
    exact Nat.min_le_right _ _
  · rw [take_raw]
    rfl

theorem same_on_line (xs : List Chunk) (oneLine : '\n' ∉ cooked xs) : raw xs = cooked xs := by
  induction xs with
  | nil => rfl
  | cons c tail ih =>
    have noBreak : normalized c ≠ '\n' ∧ '\n' ∉ cooked tail := by
      simpa [cooked, eq_comm] using oneLine
    have tailSame := ih noBreak.2
    cases c with
    | single literal =>
      change literal :: raw tail = literal :: cooked tail
      rw [tailSame]
    | crlf => exact False.elim (noBreak.1 rfl)

theorem lifted_one_line (xs : List Chunk) (first count rawFirst rawCount : Nat)
    (found : lift xs first count = some (rawFirst, rawCount))
    (oneLine : '\n' ∉ slice (cooked xs) first count) :
    slice (raw xs) rawFirst rawCount = slice (cooked xs) first count := by
  rw [(lift_some xs first count rawFirst rawCount found).2, normalized_slice]
  exact same_on_line (slice xs first count) ((normalized_slice xs first count) ▸ oneLine)

end Rbs.LineEndings
