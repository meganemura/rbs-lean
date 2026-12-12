import Rbs.GuardedCopies

/-!
Resolve an instance method in a supplied hierarchy. A root defines the
method. A subclass may override it. Parents precede their children.
No modules, method removal, singleton methods or outside classes.
-/
namespace Rbs.PriceLookup

open Piecewise (Method)

structure Decl where
  name : String
  parent : Option String
  body : Option Method

inductive Chain where
  | root (name : String) (body : Method)
  | child (name : String) (parent : Chain) (body : Option Method)

def Chain.name : Chain → String
  | .root n _ | .child n _ _ => n

def Chain.decl : Chain → Decl
  | .root n m => ⟨n, none, some m⟩
  | .child n p m => ⟨n, some p.name, m⟩

private def link (d : Decl) (seen : List Chain) : Option Chain :=
  match d.parent with
  | none => d.body.map (.root d.name)
  | some p => (seen.find? fun x => x.name == p).map (fun x => .child d.name x d.body)

private theorem link_valid {d : Decl} {seen : List Chain} {c : Chain}
    (h : link d seen = some c) : c.decl = d ∧ c.name = d.name ∧
      (∀ n p m, c = .child n p m → p ∈ seen) := by
  obtain ⟨n, parent, body⟩ := d
  cases parent with
  | none =>
    cases body <;> simp [link] at h
    subst c
    simp [Chain.decl, Chain.name]
  | some p =>
    obtain ⟨base, found, eq⟩ := Option.map_eq_some_iff.mp h
    have test := List.find?_some found
    have hn : base.name = p := beq_iff_eq.mp test
    subst c
    simp [Chain.decl, hn, List.mem_of_find?_eq_some found]
    rfl

private def build : List Decl → List Chain → Option (List Chain)
  | [], seen => some seen.reverse
  | d :: ds, seen => do
    if seen.any (fun c => c.name == d.name) then none
    else build ds ((← link d seen) :: seen)

def compile (ds : List Decl) := build ds []

private theorem build_valid {ds : List Decl} {seen cs : List Chain}
    (h : build ds seen = some cs) :
    cs.map Chain.decl = seen.reverse.map Chain.decl ++ ds ∧
    ((seen.map Chain.name).Nodup → (cs.map Chain.name).Nodup) ∧
    (∀ c ∈ seen, c ∈ cs) ∧
    ∀ c ∈ cs, c ∈ seen ∨ (∀ n p m, c = .child n p m → p ∈ cs) := by
  induction ds generalizing seen with
  | nil =>
    simp [build] at h
    subst cs
    simp
    exact ⟨(List.reverse_perm _).nodup_iff.mpr, fun _ mem => .inl mem⟩
  | cons d ds ih =>
    simp only [build] at h
    split at h
    · contradiction
    obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp h
    rename_i fresh
    obtain ⟨header, label, parent⟩ := link_valid hc
    obtain ⟨eq, nodup, superset, covered⟩ := ih rest
    refine ⟨by simpa [header] using eq, ?_, fun _ h => superset _ (List.mem_cons_of_mem _ h), ?_⟩
    · intro distinct
      apply nodup
      simp [label, distinct, List.mem_map]
      simpa using fresh
    intro x hx
    rcases covered x hx with (mem | a)
    · rcases List.mem_cons.mp mem with rfl | b
      · right
        intro n p m child
        have hp := parent n p m child
        exact superset _ (List.mem_cons_of_mem _ hp)
      · exact .inl b
    · exact .inr a


/-- Successful compilation preserves the complete ordered inventory,
with unique names and represented parents for every non-root. -/
theorem compile_valid {ds : List Decl} {cs : List Chain} (h : compile ds = some cs) :
    cs.map Chain.decl = ds ∧ (cs.map Chain.name).Nodup ∧
      ∀ n p m, Chain.child n p m ∈ cs → p ∈ cs := by
  obtain ⟨eq, unique, _, closed⟩ := build_valid h
  refine ⟨by simpa using eq, unique (by simp), ?_⟩
  intro n p m mem
  exact ((closed _ mem).resolve_left (by simp)) n p m rfl

structure Entry where
  owner : String
  body : Method

inductive Resolves : Chain → Entry → Prop where
  | root : Resolves (.root n m) ⟨n, m⟩
  | override : Resolves (.child n p (some m)) ⟨n, m⟩
  | inheritMethod : Resolves p e → Resolves (.child n p none) e

def lookup : Chain → Entry
  | .root n m | .child n _ (some m) => ⟨n, m⟩
  | .child _ p none => lookup p

theorem lookup_iff (c : Chain) (e : Entry) : lookup c = e ↔ Resolves c e := by
  constructor
  · rintro rfl
    induction c with
    | root => exact .root
    | child n p m ih =>
      cases m
      · exact .inheritMethod ih
      · exact .override
  · intro h
    induction h with
    | root | override => rfl
    | inheritMethod _ ih => exact ih

def ancestry : Chain → List String
  | .root n _ => [n]
  | .child n p _ => n :: ancestry p

def routes (target : String) (cs : List Chain) : List (String × Entry) :=
  (cs.filter fun c => target ∈ ancestry c).map fun c => (c.name, lookup c)

def candidates (target : String) (cs : List Chain) : List Method :=
  (routes target cs).map fun r => r.2.body

theorem routes_iff (target : String) (cs : List Chain) (receiver : String) (e : Entry) :
    (receiver, e) ∈ routes target cs ↔
      ∃ c ∈ cs, target ∈ ancestry c ∧ c.name = receiver ∧ Resolves c e := by
  simp [routes, List.mem_map, lookup_iff, and_assoc]

theorem candidates_iff (target : String) (cs : List Chain) (m : Method) :
    m ∈ candidates target cs ↔
      ∃ c ∈ cs, target ∈ ancestry c ∧ ∃ owner, Resolves c ⟨owner, m⟩ := by
  constructor
  · intro h
    obtain ⟨⟨name, owner, body⟩, mem, eq⟩ := List.mem_map.mp h
    obtain ⟨c, hc, ht, _, res⟩ := (routes_iff ..).mp mem
    change body = m at eq
    exact ⟨c, hc, ht, owner, eq ▸ res⟩
  · rintro ⟨c, hc, ht, owner, res⟩
    exact List.mem_map.mpr ⟨(c.name, ⟨owner, m⟩),
      (routes_iff ..).mpr ⟨c, hc, ht, rfl, res⟩, rfl⟩

/-- Supply the dispatch coverage premise for every represented receiver. -/
theorem covered {target : String} {cs : List Chain} {c : Chain} {e : Entry}
    (mem : c ∈ cs) (within : target ∈ ancestry c) (resolves : Resolves c e) :
    e.body ∈ candidates target cs :=
  (candidates_iff ..).mpr ⟨c, mem, within, e.owner, resolves⟩

theorem declared_owner {ds : List Decl} {cs : List Chain} (compiled : compile ds = some cs)
    {c : Chain} {e : Entry} (mem : c ∈ cs) (resolved : Resolves c e) :
    ∃ parent, Decl.mk e.owner parent (some e.body) ∈ ds := by
  obtain ⟨eq, _, closed⟩ := compile_valid compiled
  rw [← eq]
  induction resolved with
  | root => exact ⟨none, List.mem_map.mpr ⟨_, mem, rfl⟩⟩
  | override => exact ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩⟩
  | inheritMethod _ ih => exact ih (closed _ _ _ mem)

/-- A failing method index names a particular represented receiver and
its nearest definition, even when several classes inherit the same body. -/
theorem route_at {target : String} {cs : List Chain} {k : Nat} {m : Method}
    (found : (candidates target cs)[k]? = some m) :
    ∃ c ∈ cs, target ∈ ancestry c ∧ ∃ owner, Resolves c ⟨owner, m⟩ ∧
      (routes target cs)[k]? = some (c.name, ⟨owner, m⟩) := by
  unfold candidates at found
  rw [List.getElem?_map] at found
  obtain ⟨⟨name, owner, body⟩, atIndex, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨c, hc, ht, label, res⟩ := (routes_iff ..).mp (List.mem_of_getElem? atIndex)
  change body = m at eq
  subst body name
  exact ⟨c, hc, ht, owner, res, atIndex⟩

end Rbs.PriceLookup
