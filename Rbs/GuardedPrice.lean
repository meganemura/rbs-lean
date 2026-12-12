import Rbs.Piecewise

/-!
A caller returns early when its input satisfies a test against zero.
Otherwise it requires an Integer result from one of the listed methods.
Candidate coverage is a separate premise about runtime dispatch.
-/
namespace Rbs.GuardedPrice

open Piecewise (Test Sign sign holds run)

def Safe (guard : Test) (methods : List Piecewise.Method) : Prop :=
  ∀ m ∈ methods, ∀ n, holds guard n = false →
    Reader.Accepts Piecewise.integer (Piecewise.output (run m n))

private def bad (guard : Test) (m : Piecewise.Method) (n : Int) : Bool :=
  !holds guard n && (run m n).isNone

private theorem bad_iff (guard : Test) (m : Piecewise.Method) (n : Int) :
    bad guard m n = true ↔ holds guard n = false ∧ run m n = none := by
  simp [bad]

private theorem represented (guard : Test) (m : Piecewise.Method) (n : Int) :
    bad guard m (sign n).representative = true ↔ bad guard m n = true := by
  have eq := Piecewise.representative (sign n)
  rw [bad_iff, bad_iff, Piecewise.holds_same guard eq, ← Piecewise.nil_iff,
    ← Piecewise.nil_iff, eq]

private def candidates (methods : List Piecewise.Method) :=
  methods.zipIdx.flatMap fun p =>
    [Sign.negative, .zero, .positive].map fun s => (p.1, p.2, s.representative)

def witness (guard : Test) (methods : List Piecewise.Method) : Option (Nat × Int) :=
  ((candidates methods).find? fun x => bad guard x.1 x.2.2).map Prod.snd

private theorem located {ms : List Piecewise.Method} {m : Piecewise.Method} {i : Nat} {n : Int}
    (h : (m, i, n) ∈ candidates ms) : ms[i]? = some m := by
  obtain ⟨⟨p, j⟩, hp, found⟩ := List.mem_flatMap.mp h
  obtain ⟨s, _, eq⟩ := List.mem_map.mp found
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, _⟩ := eq
  obtain ⟨_, bound, hm⟩ := List.mem_zipIdx hp
  simp at bound hm
  exact List.getElem?_eq_some_iff.mpr ⟨bound, hm.symm⟩

theorem witness_valid {guard : Test} {methods : List Piecewise.Method} {i : Nat} {n : Int}
    (h : witness guard methods = some (i, n)) :
    ∃ m, methods[i]? = some m ∧ holds guard n = false ∧ run m n = none := by
  obtain ⟨⟨m, j, x⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
  change (j, x) = (i, n) at eq
  cases eq
  have fail := List.find?_some found
  exact ⟨m, located (List.mem_of_find?_eq_some found), (bad_iff ..).mp fail⟩

private theorem accepts_iff (v : Option Int) :
    Reader.Accepts Piecewise.integer (Piecewise.output v) ↔ v ≠ none := by
  cases v <;> simp [Piecewise.output, Piecewise.integer, Reader.Accepts,
    Arithmetic.integer, ScalarExpr.Accepts, ScalarExpr.Value.kind]

theorem witness_none_iff (guard : Test) (methods : List Piecewise.Method) :
    witness guard methods = none ↔ Safe guard methods := by
  constructor
  · intro h m hm n reaches
    rw [accepts_iff]
    intro nilResult
    have badAt := (represented guard m n).mpr ((bad_iff ..).mpr ⟨reaches, nilResult⟩)
    have mem : m ∈ methods.zipIdx.map Prod.fst := by simpa using hm
    obtain ⟨⟨p, i⟩, hp, eq⟩ := List.mem_map.mp mem
    change p = m at eq
    subst p
    have member : (m, i, (sign n).representative) ∈ candidates methods := by
      apply List.mem_flatMap.mpr
      refine ⟨(m, i), hp, List.mem_map.mpr ⟨sign n, ?_, rfl⟩⟩
      cases sign n <;> simp
    unfold witness at h
    exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) _ member badAt
  · intro safe
    cases h : witness guard methods with
    | none => rfl
    | some pair =>
      obtain ⟨i, n⟩ := pair
      obtain ⟨m, index, reaches, nilResult⟩ := witness_valid h
      exact False.elim ((accepts_iff _).mp
        (safe m (List.mem_of_getElem? index) n reaches) nilResult)

/-- Dispatch can depend on both receiver and input. Even then, a passing
check suffices whenever the implementation actually used is covered. -/
theorem dispatch_safe {guard : Test} {methods : List Piecewise.Method}
    (ok : witness guard methods = none) (dispatch : ρ → Int → Piecewise.Method)
    (covered : ∀ r n, holds guard n = false → dispatch r n ∈ methods)
    (r : ρ) (n : Int) (reaches : holds guard n = false) :
    run (dispatch r n) n ≠ none :=
  (accepts_iff _).mp ((witness_none_iff ..).mp ok _ (covered r n reaches) n reaches)

end Rbs.GuardedPrice
