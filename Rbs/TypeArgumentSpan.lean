/-! The tuple parser sees an annotation surrounded by one opening
bracket and a synthetic suffix such as a newline and a closing bracket.
The checker needs half-open character ranges
in the original source. The parser supplies the ranges inside the body. -/
namespace Rbs.TypeArgumentSpan

def slice (s : List Char) (a b : Nat) := (s.take b).drop a

private theorem inside (left text right : List Char) (a b : Nat) (le : a ≤ b) (h : b ≤ text.length) :
    slice (left ++ text ++ right) (left.length + a) (left.length + b) =
    slice text a b := by
  unfold slice
  rw [List.append_assoc, List.drop_take, ← List.drop_drop, List.drop_left, List.take_drop]
  rw [show left.length + b - (left.length + a) = b - a by omega]
  rw [Nat.add_sub_of_le le, List.take_append_of_le_length h]

def project (origin off : Nat) := origin + (off - 1)

theorem project_bounds (origin size a b : Nat)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ size + 1) :
    origin ≤ project origin a ∧ project origin a ≤ project origin b ∧
    project origin b ≤ origin + size ∧ project origin b - project origin a = b - a := by
  unfold project
  omega

theorem project_eq (left text right suffix : List Char) (a b : Nat)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ text.length + 1) :
    slice (left ++ text ++ right) (project left.length a) (project left.length b) =
      slice (['['] ++ text ++ suffix) a b := by
  have bound : b - 1 ≤ text.length := by omega
  have wrapped := inside ['['] text suffix (a-1) (b-1) (by omega) bound
  rw [show ['['].length + (a-1) = a by simp; omega, show ['['].length + (b-1) = b by simp; omega] at wrapped
  exact (inside left text right (a-1) (b-1) (by omega) bound).trans wrapped.symm

end Rbs.TypeArgumentSpan
