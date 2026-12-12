import Rbs.GuardedCopies
import Rbs.OriginEdit

/-!
A second copy program computes the receiver. The source adapter checks
that it and the integer program operate on disjoint local variables.
Each receiver slot has a supplied list of candidate implementations.
Picking the correct list and covering dynamic dispatch are distinct.
-/
namespace Rbs.GuardedReceiver

open Piecewise (Method Test holds run)
open GuardedCopies (Flow)

variable {rs ps : List String}

def select (rs : List String) (p : OriginEdit.Program)
    (groups : Fin rs.length → List Method) : Option (Fin rs.length × List Method) :=
  match Origins.positions rs p.copies p.reads with
  | some [r] => some (r, groups r)
  | _ => none

variable {p : OriginEdit.Program} {groups : Fin rs.length → List Method}
  {r : Fin rs.length} {ms : List Method} {f : Flow ps} {i : Fin ps.length} {g : Test}

/-- Arbitrary objects may be passed, including the same object twice. -/
theorem select_iff : select rs p groups = some (r, ms) ↔
    ms = groups r ∧ ∀ (α : Type) (args : Fin rs.length → α),
      Origins.execute rs p.copies p.reads args = some [args r] := by
  have eq := Origins.positions_iff rs p.copies p.reads [r]
  simp only [List.map_cons, List.map_nil] at eq
  rw [← eq]
  unfold select
  cases Origins.positions rs p.copies p.reads with
  | none => simp
  | some xs =>
    match xs with
    | [] | _ :: _ :: _ => simp
    | [j] => simp; grind

/-- Forward the lists as values through the receiver program, then check
all members of the resulting list on every reachable integer call. -/
def Safe (rs : List String) (p : OriginEdit.Program) (groups : Fin rs.length → List Method)
    (f : Flow ps) (g : Test) : Prop :=
  ∃ selected, Origins.execute rs p.copies p.reads groups = some [selected] ∧
    GuardedCopies.Safe f g selected

theorem witness_none_iff (selected : select rs p groups = some (r, ms))
    (source : GuardedCopies.Source f i) (g : Test) :
    GuardedCopies.witness f i g ms = none ↔ Safe rs p groups f g := by
  obtain ⟨eq, forward⟩ := select_iff.mp selected
  rw [GuardedCopies.witness_none_iff source]
  unfold Safe
  rw [forward _ groups, ← eq]
  simp

theorem witness_valid (selected : select rs p groups = some (r, ms))
    (source : GuardedCopies.Source f i) {k : Nat} {n : Int}
    (h : GuardedCopies.witness f i g ms = some (k, n)) :
    ∃ m, (groups r)[k]? = some m ∧ holds g (GuardedCopies.inputs i g n f.checked) = false ∧
      Origins.execute ps f.copies [f.read] (GuardedCopies.inputs i g n) = some [n] ∧ run m n = none := by
  rw [← (select_iff.mp selected).1]
  exact GuardedCopies.witness_valid source h

/-- Only the selected receiver needs a coverage assumption. Which method
is chosen can still depend on the input and the actual object. -/
theorem dispatch_safe (selected : select rs p groups = some (r, ms))
    (source : GuardedCopies.Source f i)
    (ok : GuardedCopies.witness f i g ms = none)
    (objects : Fin rs.length → ρ) (dispatch : ρ → Int → Method)
    (covered : ∀ n, dispatch (objects r) n ∈ groups r)
    (args : Fin ps.length → Int) (reached : holds g (args f.checked) = false) :
    ∃ obj n, Origins.execute rs p.copies p.reads objects = some [obj] ∧
      Origins.execute ps f.copies [f.read] args = some [n] ∧ run (dispatch obj n) n ≠ none := by
  obtain ⟨eq, forward⟩ := select_iff.mp selected
  have admitted := covered (args i)
  rw [← eq] at admitted
  have safe := (GuardedCopies.witness_none_iff source g ms).mp ok
  obtain ⟨n, actual, good⟩ := safe _ admitted args reached
  unfold GuardedCopies.Source at source
  rw [Origins.execute_map, source] at actual
  simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq,
    and_true] at actual
  subst n
  exact ⟨objects r, args i, forward _ objects, by rw [Origins.execute_map, source]; rfl, good⟩

end Rbs.GuardedReceiver
