import Rbs.KeywordReaders

/-!
An update binds defaults from pure readers, then passes locals or
old fields directly to a known constructor. Presence is independent of
the supplied value. In particular a supplied nil is still supplied.
-/
namespace Rbs.KeywordUpdate

open KeywordReaders (Constructor construct sources execute_sources)

inductive Forward where
  | localVar (key : String)
  | oldRead (key : String)
  deriving DecidableEq

inductive Origin where
  | old (key : String)
  | supplied (key : String)
  deriving DecidableEq

structure Update where
  ctor : Constructor
  defaultKey : String → String
  forward : String → Forward

abbrev Presence := String → Bool

def expected (has : Presence) (key : String) : Origin :=
  if has key then .supplied key else .old key

def selected (u : Update) (has : Presence) (key : String) : Origin :=
  match u.forward key with
  | .localVar k => if has k then .supplied k else .old (u.defaultKey k)
  | .oldRead k => .old k

def origins (u : Update) (has : Presence) :=
  (sources u.ctor).map (List.map (selected u has))

def Matches (u : Update) (has : Presence) : Prop :=
  origins u has = some (u.ctor.readers.map (expected has))

instance (u : Update) (has : Presence) : Decidable (Matches u has) :=
  inferInstanceAs (Decidable (origins u has = some (u.ctor.readers.map (expected has))))

def run (u : Update) (has : Presence) (keys : List String) (old incoming : String → α) :=
  let bound := fun k => if has k then incoming k else old (u.defaultKey k)
  construct u.ctor keys fun k =>
    match u.forward k with
    | .localVar x => bound x
    | .oldRead x => old x

def resolve (old incoming : String → α) : Origin → α
  | .old k => old k
  | .supplied k => incoming k

theorem replay (u : Update) (has : Presence) {keys : List String}
    (perm : u.ctor.parameters.Perm keys) (old incoming : String → α) :
    run u has keys old incoming =
      (origins u has).map (List.map (resolve old incoming)) := by
  unfold run origins
  rw [execute_sources _ perm, Option.map_map]
  congr 1
  funext xs
  simp only [Function.comp_apply, List.map_map]
  congr 1
  funext k
  cases h : u.forward k with
  | localVar x => cases hx : has x <;> simp [selected, h, hx, resolve]
  | oldRead x => simp [selected, h, resolve]

def Correct (u : Update) (has : Presence) : Prop :=
  ∀ keys, u.ctor.parameters.Perm keys →
    ∀ (α : Type) (old incoming : String → α),
      run u has keys old incoming =
        some (u.ctor.readers.map (fun k => if has k then incoming k else old k))

theorem matches_iff (u : Update) (has : Presence) : Matches u has ↔ Correct u has := by
  constructor
  · intro h keys perm α old incoming
    rw [replay u has perm, show origins u has = _ from h, Option.map_some, List.map_map]
    congr 2
    funext k
    cases hx : has k <;> simp [expected, hx, resolve]
  · intro h
    specialize h _ (.refl _) Origin Origin.old Origin.supplied
    rw [replay u has (.refl _)] at h
    have eq : resolve Origin.old Origin.supplied = id := by funext x; cases x <;> rfl
    simpa [Matches, eq, expected] using h

private theorem mixed (u : Update) (has : Presence) (xs ys : List String)
    (noneGiven : xs.map (selected u (fun _ => false)) = ys.map Origin.old)
    (allGiven : xs.map (selected u (fun _ => true)) = ys.map Origin.supplied) :
    xs.map (selected u has) = ys.map (expected has) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at allGiven
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at *
      refine ⟨?_, ih ys noneGiven.2 allGiven.2⟩
      have a := allGiven.1
      have b := noneGiven.1
      cases h : u.forward x with
      | oldRead k => simp [selected, h] at a
      | localVar k =>
        simp [selected, h] at a b
        subst y
        simp [selected, expected, h, b]

/-- Two symbolic executions suffice. A forwarded local can test only
its own presence bit. This does not extend to arbitrary Ruby defaults. -/
theorem extremes_iff (u : Update) :
    (Matches u (fun _ => false) ∧ Matches u (fun _ => true)) ↔
      ∀ has, Correct u has := by
  simp only [← matches_iff]
  constructor
  · rintro ⟨noneGiven, allGiven⟩ has
    cases h : sources u.ctor with
    | none => simp [Matches, origins, h] at noneGiven
    | some xs =>
      simp [Matches, origins, h] at noneGiven allGiven
      simpa [Matches, origins, h] using mixed u has xs u.ctor.readers noneGiven allGiven
  · exact fun h => ⟨h _, h _⟩

end Rbs.KeywordUpdate
