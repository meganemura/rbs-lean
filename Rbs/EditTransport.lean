/-! A single replacement partitions its source into unchanged pieces
and an edited middle. Selectors can be transported only within the
unchanged pieces. -/
namespace Rbs.EditTransport

structure Replacement where
  keptBefore : List UInt8
  removed : List UInt8
  inserted : List UInt8
  suffix : List UInt8

def before (edit : Replacement) := edit.keptBefore ++ edit.removed ++ edit.suffix

def after (edit : Replacement) := edit.keptBefore ++ edit.inserted ++ edit.suffix

def slice (bytes : List UInt8) (first count : Nat) := (bytes.drop first).take count

def transport (edit : Replacement) (first count : Nat) : Option Nat :=
  if first + count ≤ edit.keptBefore.length then some first
  else if edit.keptBefore.length + edit.removed.length ≤ first ∧ first + count ≤ (before edit).length then
    some (edit.keptBefore.length + edit.inserted.length + (first - (edit.keptBefore.length + edit.removed.length)))
  else none

private theorem slice_prefix (keptBefore' middle suffix : List UInt8) (first count : Nat)
    (fits : first + count ≤ keptBefore'.length) :
    slice (keptBefore' ++ middle ++ suffix) first count = slice keptBefore' first count := by
  have start : first ≤ keptBefore'.length := by omega
  have whole : count ≤ (keptBefore'.drop first).length := by simp only [List.length_drop]; omega
  simp [slice, List.append_assoc, List.drop_append_of_le_length start, List.take_append_of_le_length whole]

private theorem slice_suffix (keptBefore' middle suffix : List UInt8) (first count : Nat) :
    slice (keptBefore' ++ middle ++ suffix) (keptBefore'.length + middle.length + first) count =
      slice suffix first count := by
  have dropMiddle : keptBefore'.length + middle.length + first =
      (keptBefore' ++ middle).length + first := by rw [List.length_append]
  rw [dropMiddle]
  have firstPart : (keptBefore' ++ middle).length ≤ (keptBefore' ++ middle).length + first := by omega
  simp only [slice, List.drop_append, List.drop_eq_nil_of_le firstPart, List.nil_append,
    Nat.add_sub_cancel_left]

theorem transport_preserves_bytes (edit : Replacement) (first count later : Nat)
    (transported : transport edit first count = some later) :
    slice (before edit) first count = slice (after edit) later count := by
  unfold transport at transported
  split at transported <;> rename_i within
  · simp only [Option.some.injEq] at transported
    subst later
    rw [before, slice_prefix _ _ _ _ _ within, after, slice_prefix _ _ _ _ _ within]
  · split at transported <;> rename_i afterEdit
    · simp only [Option.some.injEq] at transported
      subst later
      let offset := first - (edit.keptBefore.length + edit.removed.length)
      have original : first = edit.keptBefore.length + edit.removed.length + offset := by
        dsimp [offset]
        omega
      calc
        slice (before edit) first count = slice edit.suffix offset count := by
          have sameBytes := slice_suffix edit.keptBefore edit.removed edit.suffix offset count
          rwa [← original] at sameBytes
        _ = slice (after edit) (edit.keptBefore.length + edit.inserted.length + offset) count :=
          (slice_suffix edit.keptBefore edit.inserted edit.suffix offset count).symm
    · simp at transported

theorem transport_rejects_crossing (edit : Replacement) (first count : Nat)
    (startsBeforeEnd : first < edit.keptBefore.length + edit.removed.length)
    (endsAfterStart : edit.keptBefore.length < first + count) :
    transport edit first count = none := by
  have startsInside : ¬ edit.keptBefore.length + edit.removed.length ≤ first := by omega
  have endsInside : ¬ first + count ≤ edit.keptBefore.length := by omega
  simp [transport, startsInside, endsInside]

-- CRLF contributes one LF, just as an LF line ending does.
def newlineCount (bytes : List UInt8) : Nat := bytes.count 10

def sourceLine (bytes : List UInt8) (offset : Nat) : Nat :=
  1 + newlineCount (bytes.take offset)

private theorem sourceLine_append (leading replaced suffix : List UInt8) (offset : Nat) :
    sourceLine (leading ++ replaced ++ suffix) (leading.length + replaced.length + offset) =
      1 + newlineCount leading + newlineCount replaced + newlineCount (suffix.take offset) := by
  have length : leading.length + replaced.length = (leading ++ replaced).length := by simp
  rw [length]
  simp only [sourceLine, List.take_length_add_append, newlineCount, List.count_append]
  omega

/-- A corresponding position in the unchanged suffix keeps its line
    exactly when the removed and inserted bytes contain the same number
    of line breaks. -/
theorem sourceLine_suffix_iff (edit : Replacement) (offset : Nat) :
    sourceLine (after edit) (edit.keptBefore.length + edit.inserted.length + offset) =
      sourceLine (before edit) (edit.keptBefore.length + edit.removed.length + offset) ↔
      newlineCount edit.inserted = newlineCount edit.removed := by
  rw [before, after, sourceLine_append, sourceLine_append]
  omega

theorem transport_preserves_source_line (edit : Replacement) (first count later : Nat)
    (transported : transport edit first count = some later)
    (balanced : newlineCount edit.inserted = newlineCount edit.removed) :
    sourceLine (after edit) later = sourceLine (before edit) first := by
  unfold transport at transported
  split at transported <;> rename_i fits
  · simp only [Option.some.injEq] at transported
    subst later
    have inside : first ≤ edit.keptBefore.length := by omega
    simp [sourceLine, after, before, List.append_assoc, List.take_append_of_le_length inside]
  · split at transported <;> rename_i inSuffix
    · simp only [Option.some.injEq] at transported
      subst later
      let offset := first - (edit.keptBefore.length + edit.removed.length)
      have original : first = edit.keptBefore.length + edit.removed.length + offset := by
        dsimp [offset]
        omega
      calc
        sourceLine (after edit) (edit.keptBefore.length + edit.inserted.length + offset) =
            sourceLine (before edit) (edit.keptBefore.length + edit.removed.length + offset) :=
          (sourceLine_suffix_iff edit offset).mpr balanced
        _ = sourceLine (before edit) first := congrArg (sourceLine (before edit)) original.symm
    · simp at transported

end Rbs.EditTransport
