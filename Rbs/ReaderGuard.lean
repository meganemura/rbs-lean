import Rbs.ReaderEvidence

/-!
A captured, successful read in the Integer/String/nil fragment.
The guard decides whether to supply an argument. Skipping a call
is observable, and no equivalence to an unconditional call is claimed.
-/
namespace Rbs.Reader

def truthy : Return → Bool
  | .nilValue => false
  | .scalar _ => true

def nonNil (d : Domain) : Domain := { d with nullable := false }

theorem nonNil_iff (d : Domain) (v : Return) :
    Accepts (nonNil d) v ↔ Accepts d v ∧ truthy v = true := by
  cases v <;> simp [nonNil, Accepts, truthy]

theorem guarded_values_iff (f : Domain) (vs : List Return) (v : Return) :
    Accepts (lowerBound (nonNil f) (vs.filter truthy)) v ↔
    Accepts (lowerBound f vs) v ∧ truthy v = true := by
  simp only [lowerBound_iff, nonNil_iff, List.mem_filter, or_and_right]

def guardedPossible (f g p : Domain) (vs : List Return) : Bool :=
  possible (nonNil f) g p (vs.filter truthy)

/-- Check all values that would be forwarded under this exact guard. -/
theorem guardedPossible_iff (f g p : Domain) (vs : List Return) :
    guardedPossible f g p vs = true ↔
      ∀ v, Accepts (lowerBound f vs) v → truthy v = true → Accepts p v := by
  rw [guardedPossible, possible_iff]
  constructor
  · rintro ⟨candidate, covers, fits⟩ v hv ht
    exact fits v ((least_iff _ _ _).mp covers v ((guarded_values_iff _ _ _).mpr ⟨hv, ht⟩))
  · intro h
    refine ⟨Accepts p, (least_iff _ _ _).mpr ?_, fun _ hv => hv⟩
    intro v hv
    exact (guarded_values_iff _ _ _).mp hv |>.elim (h v)

/-- None means skip. Some nilValue means actually forwarding nil. -/
def captured {S : Type} (read : S → Return × S) (state : S) : Option Return × S :=
  let (v, next) := read state
  (if truthy v then some v else none, next)

def repeated {S : Type} (read : S → Return × S) (state : S) : Option Return × S :=
  let (first, next) := read state
  if truthy first then
    let (second, last) := read next
    (some second, last)
  else (none, next)

/-- The check is conditional on a specific admitted return. State after
    selection is exactly the state after that read, even when it skips. -/
theorem captured_safe {f g p : Domain} {vs : List Return}
    (ok : guardedPossible f g p vs = true) {S : Type} (read : S → Return × S)
    (state : S) (covered : Accepts (lowerBound f vs) (read state).1) :
    (captured read state).2 = (read state).2 ∧
      ∀ arg, (captured read state).1 = some arg → Accepts p arg := by
  refine ⟨rfl, ?_⟩
  intro arg supplied
  by_cases ht : truthy (read state).1 = true
  · have eq : (read state).1 = arg := by simpa [captured, ht] using supplied
    rw [← eq]
    exact (guardedPossible_iff _ _ _ _).mp ok _ covered ht
  · simp [captured, ht] at supplied

/-- Re-evaluation needs both the same value and the same resulting
    state on a second successful read whenever the first was truthy. -/
theorem repeated_iff {S : Type} (read : S → Return × S) (state : S) :
    repeated read state = captured read state ↔
      (truthy (read state).1 = true → read (read state).2 = read state) := by
  by_cases ht : truthy (read state).1 = true
  · simp [repeated, captured, ht, Prod.ext_iff]
  · simp [repeated, captured, ht]

end Rbs.Reader
