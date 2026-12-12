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

end Rbs.UpdatePair
