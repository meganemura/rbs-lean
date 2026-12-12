import Rbs.GuardedPrice
import Rbs.Origins

/-!
Check a parameter, execute a sequence of local copies and pass a local
to a method. Parameters are independently quantified integers. The
receiver and its candidate implementations stay fixed across the copies.
-/

namespace Rbs.GuardedCopies

open Piecewise (Method Test holds run)

structure Flow (ps : List String) where
  checked : Fin ps.length
  copies : List Origins.Copy
  read : String

variable {ps : List String}

def Safe (f : Flow ps) (g : Test) (ms : List Method) : Prop :=
  ∀ m ∈ ms, ∀ args : Fin ps.length → Int, holds g (args f.checked) = false →
    ∃ n, Origins.execute ps f.copies [f.read] args = some [n] ∧ run m n ≠ none

def Source (f : Flow ps) (i : Fin ps.length) : Prop :=
  Origins.positions ps f.copies [f.read] = some [i]

private theorem read_at {f : Flow ps} {i : Fin ps.length} (src : Source f i)
    (args : Fin ps.length → Int) :
    Origins.execute ps f.copies [f.read] args = some [args i] := by
  unfold Source at src
  rw [Origins.execute_map, src]
  rfl

/-- If the read comes from another input, cover both half-lines. -/
def witness (f : Flow ps) (i : Fin ps.length) (g : Test) (ms : List Method) :
    Option (Nat × Int) :=
  if i = f.checked then GuardedPrice.witness g ms
  else GuardedPrice.witness .lt ms <|> GuardedPrice.witness .ge ms

private def reaches : Test → Int
  | .le | .eq => 1
  | .ge => -1
  | _ => 0

private theorem reaches_false (g : Test) : holds g (reaches g) = false := by
  cases g <;> decide

/-- Use the failing amount at its actual source, and a value passing the
guard everywhere else. This also works when both origins coincide. -/
def inputs {size : Nat} (i : Fin size) (g : Test) (n : Int) (j : Fin size) : Int :=
  if j = i then n else reaches g

variable {f : Flow ps} {i : Fin ps.length} {g : Test} {ms : List Method}

theorem witness_valid (src : Source f i) {k : Nat} {n : Int}
    (h : witness f i g ms = some (k, n)) :
    ∃ m, ms[k]? = some m ∧ holds g (inputs i g n f.checked) = false ∧
      Origins.execute ps f.copies [f.read] (inputs i g n) = some [n] ∧ run m n = none := by
  have actual := read_at src (inputs i g n)
  simp only [inputs, if_true] at actual
  unfold witness at h
  split at h
  · rename_i eq
    obtain ⟨m, index, reach, bad⟩ := GuardedPrice.witness_valid h
    exact ⟨m, index, by simpa [inputs, eq] using reach, actual, bad⟩
  · rename_i ne
    have reach : holds g (inputs i g n f.checked) = false := by
      simp [inputs, Ne.symm ne, reaches_false]
    cases h₁ : GuardedPrice.witness .lt ms with
    | none =>
      simp [h₁] at h
      obtain ⟨m, index, _, bad⟩ := GuardedPrice.witness_valid h
      exact ⟨m, index, reach, actual, bad⟩
    | some p =>
      have hp : p = (k, n) := by simpa [h₁] using h
      subst p
      obtain ⟨m, index, _, bad⟩ := GuardedPrice.witness_valid h₁
      exact ⟨m, index, reach, actual, bad⟩

private theorem nonnil (h : GuardedPrice.witness g ms = none) {m : Method}
    (hm : m ∈ ms) (n : Int) (reached : holds g n = false) : run m n ≠ none :=
  GuardedPrice.dispatch_safe h (fun (_ : Unit) _ => m) (fun _ _ _ => hm) () n reached

theorem witness_none_iff (src : Source f i) (g : Test) (ms : List Method) :
    witness f i g ms = none ↔ Safe f g ms := by
  constructor
  · intro ok m hm args reached
    refine ⟨args i, read_at src args, ?_⟩
    unfold witness at ok
    split at ok
    · rename_i eq
      exact nonnil ok hm _ (eq.symm ▸ reached)
    · have both : GuardedPrice.witness .lt ms = none ∧ GuardedPrice.witness .ge ms = none := by
        cases h₁ : GuardedPrice.witness .lt ms <;> simp [h₁] at ok ⊢
        exact ok
      by_cases sign : args i < 0
      · exact nonnil both.2 hm _ (by simp [holds, sign])
      · exact nonnil both.1 hm _ (by simp [holds, sign])
  · intro safe
    cases h : witness f i g ms with
    | none => rfl
    | some pair =>
      obtain ⟨k, n⟩ := pair
      obtain ⟨m, index, reached, actual, bad⟩ := witness_valid src h
      obtain ⟨a, read, good⟩ := safe m (List.mem_of_getElem? index) _ reached
      rw [actual] at read
      cases read
      exact False.elim (good bad)

end Rbs.GuardedCopies
