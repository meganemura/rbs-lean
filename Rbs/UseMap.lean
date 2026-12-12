import Rbs.SorterUses

/-!
One relative reference in a pair of independently expanded environments.
Each group is one explicit binding or all direct children of one wildcard.
Within a group, local names are distinct. The Ruby side supplies groups,
fallback lookup and the inventory of declared paths.
-/
namespace Rbs.UseMap
open SorterUses

structure Snapshot where
  groups : List (List Binding)
  fallback : Option Path
  known : List Path
  rejectEmpty : Bool

/-- A successful map construction can still have no import for this name. -/
def builds (s : Snapshot) : Bool :=
  !s.rejectEmpty || !s.groups.any List.isEmpty

def update (acc next : Option Path) := next.or acc

/-- Independent description of priority, searching the remaining clauses first. -/
def latest : List (Option Path) → Option Path
  | [] => none
  | hit :: rest => (latest rest).or hit

theorem last_match (hits : List (Option Path)) (initial : Option Path) :
    hits.foldl update initial = (latest hits).or initial := by
  induction hits generalizing initial with
  | nil => rfl
  | cons hit rest ih =>
    rw [List.foldl_cons, ih]
    cases latestRest : latest rest <;> cases hit <;> simp [update, latest, latestRest, Option.or]

def matchesFor (s : Snapshot) (key : String) := s.groups.map (·.lookup key)

def selected (s : Snapshot) (key : String) :=
  (matchesFor s key).foldl update s.fallback

/-- A final explicit alias for the queried name always wins if map construction succeeds.
This says nothing about whether that alias still points to a declaration. -/
theorem final_alias (s : Snapshot) (key : String) (path : Path) :
    selected { s with groups := s.groups ++ [[(key, path)]] } key = some path := by
  simp [selected, matchesFor, List.foldl_append, update, Option.or]

def target (s : Snapshot) (key : String) (suffix : Path) : Option Path :=
  if builds s then
    match selected s key with
    | none => none
    | some head =>
      let path := head ++ suffix
      if path ∈ s.known then some path else none
  else none

def acceptable (a b : Snapshot) (key : String) (suffix : Path) : Bool :=
  match target a key suffix with
  | none => false
  | some path => decide (target b key suffix = some path)

/-- A result must name an existing declaration, even for explicit aliases. -/
theorem target_iff (s : Snapshot) (key : String) (suffix path : Path) :
    target s key suffix = some path ↔
      builds s = true ∧ ∃ head, (latest (matchesFor s key)).or s.fallback = some head ∧
        path = head ++ suffix ∧ path ∈ s.known := by
  simp only [target, selected, last_match]
  cases hb : builds s <;>
    cases hh : (latest (matchesFor s key)).or s.fallback <;>
    simp [eq_comm]
  constructor
  · rintro ⟨mem, rfl⟩
    exact ⟨rfl, mem⟩
  · rintro ⟨rfl, mem⟩
    exact ⟨mem, rfl⟩

/-- Both environments must build, select the same head and contain the full path. -/
theorem acceptable_iff (a b : Snapshot) (key : String) (suffix : Path) :
    acceptable a b key suffix = true ↔
      builds a = true ∧ builds b = true ∧ ∃ head,
        (latest (matchesFor a key)).or a.fallback = some head ∧
        (latest (matchesFor b key)).or b.fallback = some head ∧
        head ++ suffix ∈ a.known ∧ head ++ suffix ∈ b.known := by
  constructor
  · unfold acceptable
    cases ha : target a key suffix with
    | none => simp
    | some path =>
      intro h
      obtain ⟨ok₁, x, hx, px, mem₁⟩ := (target_iff ..).mp ha
      obtain ⟨ok₂, y, hy, py, mem₂⟩ := (target_iff ..).mp (of_decide_eq_true h)
      have heq : x = y := List.append_cancel_right (px.symm.trans py)
      subst y path
      exact ⟨ok₁, ok₂, x, hx, hy, mem₁, mem₂⟩
  · rintro ⟨ok₁, ok₂, head, hx, hy, mem₁, mem₂⟩
    have ha := (target_iff a key suffix (head ++ suffix)).mpr ⟨ok₁, head, hx, rfl, mem₁⟩
    have hb := (target_iff b key suffix (head ++ suffix)).mpr ⟨ok₂, head, hy, rfl, mem₂⟩
    simp [acceptable, ha, hb]


/-- After independently checking both endpoints, comparison reduces to the
selected heads. This theorem has no built-in assumption about a validator. -/
theorem checked_iff (a b : Snapshot) (key : String) (suffix before after : Path)
    (ha : target a key suffix = some before)
    (hb : target b key suffix = some after) :
    acceptable a b key suffix = true ↔ selected a key = selected b key := by
  obtain ⟨_, x, hx, rfl, _⟩ := (target_iff ..).mp ha
  obtain ⟨_, y, hy, rfl, _⟩ := (target_iff ..).mp hb
  simp [acceptable, ha, hb, selected, last_match, hx, hy, eq_comm]

/-- This extra policy inspects all explicit imports in the edited file,
including earlier bindings shadowed by later clauses. -/
def dangling (s : Snapshot) (explicit : List Path) : List Path :=
  explicit.filter fun p => decide (p ∉ s.known)

theorem dangling_iff (s : Snapshot) (explicit : List Path) (p : Path) :
    p ∈ dangling s explicit ↔ p ∈ explicit ∧ p ∉ s.known := by
  simp [dangling]

def afterChecks (a b : Snapshot) (key : String) (explicit : List Path) : Bool :=
  decide (selected a key = selected b key) && (dangling b explicit).isEmpty

/-- These are precisely the two remaining checks for the stronger edit
policy, conditional on existing targets for this reference at both ends. -/
theorem afterChecks_iff (a b : Snapshot) (key : String) (suffix before after : Path)
    (explicit : List Path) (ha : target a key suffix = some before)
    (hb : target b key suffix = some after) :
    afterChecks a b key explicit = true ↔
      acceptable a b key suffix = true ∧ ∀ p ∈ explicit, p ∈ b.known := by
  rw [checked_iff a b key suffix before after ha hb]
  simp [afterChecks, dangling, List.filter_eq_nil_iff]

end Rbs.UseMap
