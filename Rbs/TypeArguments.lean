/-! Project a parser result to ordered entries. Each flag states whether
the source immediately following the reported span exposes a separator.
Parsing and the boundaries of the intended entries are supplied by Ruby. -/
namespace Rbs.TypeArguments

structure Slot (α : Type) where
  value : α
  comma : Bool

variable {α : Type}

def read : List (Slot α) → List α
  | [] => []
  | s :: rest => s.value :: if s.comma then read rest else []

def Reachable (slots : List (Slot α)) : Prop :=
  ∀ i, ∀ h : i + 1 < slots.length, (slots[i]'(by omega)).comma = true

theorem tail_iff (s : Slot α) (rest : List (Slot α)) :
    Reachable (s :: rest) ↔ (rest ≠ [] → s.comma = true) ∧ Reachable rest := by
  constructor
  · intro h
    constructor
    · intro present
      have enough : 0 + 1 < (s :: rest).length := by
        cases rest <;> simp_all
      exact h 0 enough
    · intro i hi
      simpa using h (i+1) (by simp; omega)
  · rintro ⟨h, tail⟩ (_|i) hi
    · simp at hi
      exact h (List.ne_nil_of_length_pos hi)
    · simpa using tail i (by simp at hi; omega)

theorem all_iff (slots : List (Slot α)) :
    read slots = slots.map Slot.value ↔ Reachable slots := by
  induction slots with
  | nil => simp [read, Reachable]
  | cons s rest ih =>
    rw [tail_iff]
    cases hc : s.comma
    · cases rest <;> simp [read, hc, Reachable]
    · simp [read, hc, ih]

theorem read_prefix (slots : List (Slot α)) : read slots <+: slots.map Slot.value := by
  induction slots with
  | nil => simp [read]
  | cons s rest ih =>
    cases hc : s.comma <;> simp [read, hc, ih]

theorem arity_iff (slots : List (Slot α)) :
    (read slots).length = slots.length ↔ Reachable slots := by
  rw [← all_iff]
  constructor
  · intro eq
    exact (read_prefix slots).eq_of_length (by simp [eq])
  · intro eq
    simp [eq]

end Rbs.TypeArguments
