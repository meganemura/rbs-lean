import Std

/-! Convert columns within one line of decoded Unicode text. Reject
    positions inside a UTF-8 sequence or between UTF-16 surrogates. -/
namespace Rbs.SourcePosition

inductive Unit where
  | utf8
  | scalar
  | utf16

def supplementary (c : Char) : Bool := decide (0xffff < c.toNat)

def width : Unit → Char → Nat
  | .utf8, c => c.utf8Size
  | .scalar, _ => 1
  | .utf16, c => if supplementary c then 2 else 1

theorem width_pos (u : Unit) (c : Char) : 0 < width u c := by
  cases u with
  | utf8 => exact Char.utf8Size_pos c
  | scalar => simp [width]
  | utf16 => by_cases h : supplementary c <;> simp [width, h]

def column (u : Unit) : List Char → Nat
  | [] => 0
  | c :: rest => width u c + column u rest

theorem utf16_extra (xs : List Char) :
    column .utf16 xs = xs.length + (xs.filter supplementary).length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    by_cases h : supplementary c <;> simp [column, width, h, ih] <;> omega

def decode (u : Unit) : List Char → Nat → Option Nat
  | _, 0 => some 0
  | [], _ + 1 => none
  | c :: rest, n + 1 =>
    if width u c ≤ n + 1 then (decode u rest (n + 1 - width u c)).map Nat.succ else none

theorem decode_iff (u : Unit) (xs : List Char) (n chars : Nat) :
    decode u xs n = some chars ↔ chars ≤ xs.length ∧ column u (xs.take chars) = n := by
  induction xs generalizing n chars with
  | nil => cases n <;> cases chars <;> simp [decode, column]
  | cons c rest ih =>
    have positive := width_pos u c
    cases n with
    | zero =>
      cases chars with
      | zero => simp [decode, column]
      | succ chars => simp [decode, column, Nat.ne_of_gt positive]
    | succ n =>
      cases chars with
      | zero =>
        by_cases fits : width u c ≤ n + 1
        · cases step : decode u rest (n + 1 - width u c) <;> simp [decode, fits, step, column]
        · simp [decode, fits, column]
      | succ chars =>
        by_cases fits : width u c ≤ n + 1
        · rw [decode, if_pos fits]
          simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right, ih, List.length_cons,
            Nat.succ_le_succ_iff, List.take_succ_cons, column]
          omega
        · simp [decode, fits, column]
          omega

end Rbs.SourcePosition
