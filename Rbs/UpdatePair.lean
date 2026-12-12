import Rbs.KeywordUpdate

/-!
Two calls replace a single field. A sender can choose either the
current local or the receiver's previous value at each call. A correct
final result alone does not imply a correct intermediate value.
-/
namespace Rbs.UpdatePair

open KeywordUpdate (Update Matches run matches_iff)

abbrev Fields (α : Type) := String → α

def onlyKey (key k : String) : Bool := k == key

def replace (key : String) (old : Fields α) (v : α) : Fields α :=
  fun k => if k = key then v else old k

/-- The result is represented extensionally by its immediate readers.
The constructor can receive keywords in any order. -/
def Call (u : Update) (key : String) (old : Fields α) (arg : α) (result : Fields α) : Prop :=
  ∃ keys, u.ctor.parameters.Perm keys ∧
    run u (onlyKey key) keys old (fun _ => arg) = some (u.ctor.readers.map result)

variable {u : Update} {key : String} {old mid last : Fields α} {a b : α}

theorem call_iff (ok : Matches u (onlyKey key)) :
    Call u key old a mid ↔ ∀ k ∈ u.ctor.readers, mid k = replace key old a k := by
  have eq := (matches_iff ..).mp ok
  constructor
  · rintro ⟨keys, perm, h⟩
    rw [eq _ perm] at h
    simpa [List.map_inj_left, onlyKey, replace] using h.symm
  · intro h
    refine ⟨_, .refl _, ?_⟩
    rw [eq _ (.refl _)]
    simpa [List.map_inj_left, onlyKey, replace] using
      (show u.ctor.readers.map (replace key old a) = u.ctor.readers.map mid from
        (List.map_congr_left h).symm)

/-- Reusing the first result as the second receiver keeps every other
field. No ordering or other property of the arrays is assumed. -/
theorem compose (ok : Matches u (onlyKey key))
    (first : Call u key old a mid) (second : Call u key mid b last) :
    ∀ k ∈ u.ctor.readers, last k = replace key old b k := by
  intro k mem
  rw [(call_iff ok).mp second k mem]
  rw [replace, (call_iff ok).mp first k mem]
  by_cases h : k = key <;> simp [replace, h]

def argument (fresh : Bool) (key : String) (receiver : Fields α) (v : α) :=
  if fresh then v else receiver key

def Preserves (u : Update) (key : String) (firstFresh secondFresh trace : Bool) : Prop :=
  ∀ (α : Type) (old mid last : Fields α) (x y : α),
    Call u key old (argument firstFresh key old x) mid →
    Call u key mid (argument secondFresh key mid y) last →
    ∀ k ∈ u.ctor.readers, (trace = true → mid k = replace key old x k) ∧
      last k = replace key old y k

theorem preserves_iff (ok : Matches u (onlyKey key)) (existsKey : key ∈ u.ctor.readers)
    (firstFresh secondFresh trace : Bool) :
    Preserves u key firstFresh secondFresh trace ↔
      (trace = true → firstFresh = true) ∧ secondFresh = true := by
  constructor
  · intro h
    let before : Fields Nat := fun _ => 0
    let between := replace key before (argument firstFresh key before 1)
    let finalFields := replace key between (argument secondFresh key between 2)
    have test := h Nat before between finalFields 1 2
      ((call_iff ok).mpr (fun _ _ => rfl)) ((call_iff ok).mpr (fun _ _ => rfl)) key existsKey
    cases firstFresh <;> cases secondFresh <;> simp_all [finalFields, between, before, replace, argument]
  · rintro ⟨hx, rfl⟩ α old mid last x y first second k mem
    refine ⟨?_, compose ok first second k mem⟩
    intro tr
    simpa [argument, hx tr] using (call_iff ok).mp first k mem

/-- The next local is computed from the first result's updated field.
Both runs have the same pure continuation and pass its value directly. -/
def SameAfter (u : Update) (key : String) (old : Fields α) (x y : α)
    (next : α → α) (view : α → β) : Prop :=
  ∀ left right finalLeft finalRight,
    Call u key old x left → Call u key old y right →
    Call u key left (next (left key)) finalLeft →
    Call u key right (next (right key)) finalRight →
    view (finalLeft key) = view (finalRight key)

private theorem output (ok : Matches u (onlyKey key)) (existsKey : key ∈ u.ctor.readers)
    (next : α → α) (first : Call u key old a mid)
    (second : Call u key mid (next (mid key)) last) :
    last key = next a := by
  have eq := (call_iff ok).mp first key existsKey
  simpa [replace, show mid key = a by simpa [replace] using eq] using
    compose ok first second key existsKey

theorem sameAfter_iff (ok : Matches u (onlyKey key)) (existsKey : key ∈ u.ctor.readers)
    (next : α → α) (view : α → β) :
    SameAfter u key old a b next view ↔ view (next a) = view (next b) := by
  constructor
  · intro h
    let left := replace key old a
    let right := replace key old b
    have direct (r : Fields α) (v : α) : Call u key r v (replace key r v) :=
      (call_iff ok).mpr fun _ _ => rfl
    have observed := h left right _ _ (direct old a) (direct old b)
      (direct left _) (direct right _)
    simpa [left, right, replace] using observed
  · intro h l r p q first second endL endR
    rw [output ok existsKey next first endL, output ok existsKey next second endR, h]

/-- Any view with two distinguishable results suffices to witness a
difference for some continuation. Nothing asserts that a specific
sorting operation will expose every difference. -/
theorem allContinuations_iff (ok : Matches u (onlyKey key)) (existsKey : key ∈ u.ctor.readers)
    (view : α → β) (separates : ∃ p q, view p ≠ view q) :
    (∀ next, SameAfter u key old a b next view) ↔ a = b := by
  classical
  simp only [sameAfter_iff ok existsKey]
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨p, q, diff⟩ := separates
    exact diff (by simpa [Ne.symm ne] using h (fun v => if v = a then p else q))
  · rintro rfl _
    rfl

/-- The original constructs an intermediate object and then reads it.
The edit passes b directly to the shared pure continuation and calls
update on the original receiver only once. Compare the reader values,
with no equality assumption on the two last arguments. -/
def Bypass (u : Update) (key : String) (old : Fields α) (a b : α)
    (next : α → α) : Prop :=
  ∀ mid original edited,
    Call u key old a mid →
    Call u key mid (next (mid key)) original →
    Call u key old (next b) edited →
    ∀ k ∈ u.ctor.readers, original k = edited k

theorem bypass_iff (ok : Matches u (onlyKey key)) (existsKey : key ∈ u.ctor.readers)
    (next : α → α) :
    Bypass u key old a b next ↔ next a = next b := by
  constructor
  · intro h
    let middle := replace key old a
    have direct (r : Fields α) (v : α) : Call u key r v (replace key r v) :=
      (call_iff ok).mpr fun _ _ => rfl
    have observed := h middle _ _ (direct old a)
      (direct middle _) (direct old _) key existsKey
    simpa [middle, replace] using observed
  · intro eq middle original edited first second single k mem
    have got : middle key = a := by
      simpa [replace] using (call_iff ok).mp first key existsKey
    rw [compose ok first second k mem, (call_iff ok).mp single k mem, got, eq]

theorem bypass_all_iff (ok : Matches u (onlyKey key)) (existsKey : key ∈ u.ctor.readers) :
    (∀ next, Bypass u key old a b next) ↔ a = b := by
  simp only [bypass_iff ok existsKey]
  exact ⟨fun h => h id, fun h next => congrArg next h⟩

end Rbs.UpdatePair
