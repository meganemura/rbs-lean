import Rbs.Reader

/-! Fixed tuples as snapshots and as shared arrays with in-bounds writes. -/
namespace Rbs.Tuple
open Reader (Domain Return)

abbrev Shape := List Domain
abbrev Values := List Return

def Accepts : Shape → Values → Prop
  | [], [] => True
  | a :: as, x :: xs => Reader.Accepts a x ∧ Accepts as xs
  | _, _ => False

def Includes (a b : Shape) := ∀ xs, Accepts a xs → Accepts b xs

def sample (a : Domain) := Return.scalar (ScalarExpr.sample a.scalar)

theorem sample_ok (a : Domain) : Reader.Accepts a (sample a) := ScalarExpr.sample_accepts _

theorem samples_ok (as : Shape) : Accepts as (as.map sample) := by
  induction as with
  | nil => trivial
  | cons a as ih => exact ⟨sample_ok a, ih⟩

def miss (a b : Domain) : Option Return :=
  if a.nullable && !b.nullable then some .nilValue
  else (ScalarExpr.witness a.scalar b.scalar).map Return.scalar

private theorem miss_none (a b : Domain) :
    miss a b = none ↔ ∀ v, Reader.Accepts a v → Reader.Accepts b v := by
  have both : (∀ v, Reader.Accepts a v → Reader.Accepts b v) ↔
      (a.nullable = true → b.nullable = true) ∧ ScalarExpr.Spec a.scalar b.scalar := by
    constructor
    · exact fun h => ⟨h .nilValue, fun x => h (.scalar x)⟩
    · rintro ⟨hn, hs⟩ (_ | x)
      · exact hn
      · exact hs x
  rw [both, ← ScalarExpr.witness_none_iff, miss]
  cases a.nullable <;> cases b.nullable <;> simp

private theorem miss_some {a b : Domain} {v : Return} (h : miss a b = some v) :
    Reader.Accepts a v ∧ ¬ Reader.Accepts b v := by
  unfold miss at h
  split at h
  · rename_i nullable
    cases h
    simpa [Reader.Accepts] using nullable
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ScalarExpr.witness_valid hw

/-- A complete source tuple, even when its length is the mismatch. -/
def witness : Shape → Shape → Option Values
  | [], [] => none
  | [], _ :: _ => some []
  | a :: as, [] => some ((a :: as).map sample)
  | a :: as, b :: bs =>
    match miss a b with
    | some x => some (x :: as.map sample)
    | none => (witness as bs).map (sample a :: ·)

theorem witness_valid {as bs : Shape} {xs : Values} (h : witness as bs = some xs) :
    Accepts as xs ∧ ¬ Accepts bs xs := by
  induction as generalizing bs xs with
  | nil =>
    cases bs <;> simp [witness] at h
    subst xs
    simp [Accepts]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [witness, Option.some.injEq] at h
      subst xs
      exact ⟨samples_ok _, id⟩
    | cons b bs =>
      rw [witness] at h
      split at h
      · rename_i hx
        cases h
        exact ⟨⟨(miss_some hx).1, samples_ok _⟩, fun ok => (miss_some hx).2 ok.1⟩
      · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨⟨sample_ok a, (ih hy).1⟩, fun ok => (ih hy).2 ok.2⟩

theorem witness_none_iff (as bs : Shape) : witness as bs = none ↔ Includes as bs := by
  constructor
  · induction as generalizing bs with
    | nil => cases bs <;> simp [witness, Includes]
    | cons a as ih =>
      cases bs with
      | nil => simp [witness]
      | cons b bs =>
        intro h xs ok
        rw [witness] at h
        split at h
        · contradiction
        · rename_i hx
          cases xs with
          | nil => contradiction
          | cons x xs =>
            exact ⟨(miss_none a b).mp hx x ok.1, ih _ (Option.map_eq_none_iff.mp h) xs ok.2⟩
  · intro incl
    cases h : witness as bs with
    | none => rfl
    | some xs => exact False.elim ((witness_valid h).2 (incl _ (witness_valid h).1))

/-- The callee may replace a slot by any value its annotation allows.
    Both names denote the same fixed-length array. -/
def Writes (as bs : Shape) :=
  as.length = bs.length ∧
  ∀ xs, Accepts as xs → ∀ i b, bs[i]? = some b →
    ∀ v, Reader.Accepts b v → Accepts as (xs.set i v)

theorem writes_iff (as bs : Shape) : Writes as bs ↔ Includes bs as := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [Writes, Includes]
    | cons b bs =>
      constructor
      · simp [Writes]
      · intro h
        exact False.elim (h _ (samples_ok _))
  | cons a as ih =>
    cases bs with
    | nil =>
      constructor
      · simp [Writes]
      · intro h
        exact False.elim (h [] trivial)
    | cons b bs =>
      constructor
      · intro h ys accept
        have tail : Writes as bs := by
          refine ⟨Nat.succ.inj h.1, ?_⟩
          intro xs hx i d hd v hv
          exact (h.2 (sample a :: xs) ⟨sample_ok a, hx⟩ (i+1) d hd v hv).2
        cases ys with
        | nil => contradiction
        | cons y ys =>
          exact ⟨(h.2 _ (samples_ok _) 0 b rfl y accept.1).1, (ih _).mp tail _ accept.2⟩
      · intro incl
        have head : ∀ v, Reader.Accepts b v → Reader.Accepts a v :=
          fun v hv => (incl (v :: bs.map sample) ⟨hv, samples_ok _⟩).1
        have tail := (ih bs).mpr (fun vs ok => (incl (sample b :: vs) ⟨sample_ok b, ok⟩).2)
        refine ⟨congrArg Nat.succ tail.1, ?_⟩
        intro xs hx i d hd v hv
        cases xs with
        | nil => contradiction
        | cons x xs =>
          cases i with
          | zero =>
            simp at hd
            subst d
            exact ⟨head _ hv, hx.2⟩
          | succ i => exact ⟨hx.1, tail.2 _ hx.2 i d hd v hv⟩

theorem shared_iff (a b : Shape) :
    (witness a b = none ∧ witness b a = none) ↔ Includes a b ∧ Writes a b := by
  rw [witness_none_iff, witness_none_iff, writes_iff]


/-- The first in-bounds write which can break the source type.
    Run after checking that the original tuple fits the parameter. -/
def change : Shape → Shape → Option (Nat × Return)
  | a :: as, b :: bs =>
    match miss b a with
    | some v => some (0, v)
    | none => (change as bs).map (fun (i, v) => (i+1, v))
  | _, _ => none

theorem change_none_iff {as bs : Shape} (readable : Includes as bs) :
    change as bs = none ↔ Writes as bs := by
  have len := ((writes_iff bs as).mpr readable).1
  rw [writes_iff, ← witness_none_iff]
  clear readable
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [change, witness]
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      rw [change, witness]
      cases miss b a <;> simp [ih (Nat.succ.inj len)]

/-- For every well-typed source array the reported write is permitted
    through the target alias and invalidates the original type. -/
theorem change_valid {as bs : Shape} {i : Nat} {v : Return} (h : change as bs = some (i, v)) :
    (∃ d, bs[i]? = some d ∧ Reader.Accepts d v) ∧
    (∀ xs, Accepts as xs → ¬ Accepts as (xs.set i v)) := by
  induction as generalizing i bs with
  | nil => simp [change] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [change] at h
    | cons b bs =>
      rw [change] at h
      split at h
      · rename_i hm
        cases h
        refine ⟨⟨b, rfl, (miss_some hm).1⟩, ?_⟩
        rintro (_ | ⟨x, xs⟩) hx
        · contradiction
        · exact fun after => (miss_some hm).2 after.1
      · obtain ⟨⟨j, w⟩, hw, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨⟨d, hd, hv⟩, broken⟩ := ih hw
        refine ⟨⟨d, hd, hv⟩, ?_⟩
        rintro (_ | ⟨x, xs⟩) hx
        · contradiction
        · exact fun after => broken xs hx.2 after.2

inductive Access where
  | read
  | shared

inductive Verdict where
  | ok
  | readFailure (values : Values)
  | writeFailure (before : Values) (index : Nat) (value : Return)

def check (mode : Access) (a b : Shape) : Verdict :=
  match witness a b with
  | some vs => .readFailure vs
  | none =>
    match mode, change a b with
    | .shared, some (i, v) => .writeFailure (a.map sample) i v
    | _, _ => .ok

theorem check_iff (mode : Access) (a b : Shape) :
    check mode a b = .ok ↔ Includes a b ∧ (mode = .shared → Writes a b) := by
  cases h : witness a b with
  | some xs => simp [check, h, ← witness_none_iff]
  | none =>
    have incl := (witness_none_iff _ _).mp h
    cases mode <;> cases e : change a b <;> simp [check, h, incl, ← change_none_iff incl, e]

theorem read_failure {mode : Access} {a b : Shape} {vs : Values}
    (h : check mode a b = .readFailure vs) : Accepts a vs ∧ ¬ Accepts b vs := by
  unfold check at h
  split at h
  · cases h
    exact witness_valid (by assumption)
  · split at h <;> contradiction

theorem write_failure {mode : Access} {a b : Shape} {xs : Values} {i : Nat} {v : Return}
    (h : check mode a b = .writeFailure xs i v) :
    mode = .shared ∧ Accepts a xs ∧ Accepts b xs ∧
      Accepts b (xs.set i v) ∧ ¬ Accepts a (xs.set i v) := by
  unfold check at h
  split at h
  · contradiction
  · rename_i hw
    split at h
    · rename_i idx val bad
      cases h
      obtain ⟨⟨d, slot, allowed⟩, reject⟩ := change_valid bad
      have before := (witness_none_iff _ _).mp hw _ (samples_ok a)
      have self : Writes b b := (writes_iff _ _).mpr fun _ h => h
      exact ⟨rfl, samples_ok _, before, self.2 _ before _ d slot _ allowed, reject _ (samples_ok _)⟩
    · contradiction

/-- A direct assignment at a known in-bounds slot may be safer than
    allowing the callee every update licensed by its parameter type. -/
theorem set_iff {shape : Shape} {xs : Values} {i : Nat} {d : Domain}
    (initial : Accepts shape xs) (slot : shape[i]? = some d) (v : Return) :
    Accepts shape (xs.set i v) ↔ Reader.Accepts d v := by
  induction shape generalizing xs i with
  | nil => simp at slot
  | cons head rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases i with
      | zero =>
        simp at slot
        subst d
        exact ⟨fun h => h.1, fun ok => ⟨ok, initial.2⟩⟩
      | succ i =>
        have tail := ih initial.2 (i := i) slot
        exact ⟨fun h => tail.mp h.2, fun ok => ⟨initial.1, tail.mpr ok⟩⟩

/-- Reuse the snapshot checker for a singleton tuple containing the RHS.
    This equivalence assumes the original array satisfies its contract. -/
theorem store_iff {shape : Shape} {i : Nat} {d : Domain}
    (slot : shape[i]? = some d) (rhs : Domain) :
    check .read [rhs] [d] = .ok ↔
      ∀ xs, Accepts shape xs → ∀ v, Reader.Accepts rhs v → Accepts shape (xs.set i v) := by
  rw [check_iff]
  constructor
  · intro h xs hx v hv
    exact (set_iff hx slot v).mpr (h.1 [v] ⟨hv, trivial⟩).1
  · intro h
    refine ⟨?_, by simp⟩
    rintro (_ | ⟨v, vs⟩) ok
    · contradiction
    · exact ⟨(set_iff (samples_ok shape) slot v).mp (h _ (samples_ok shape) v ok.1), ok.2⟩

/-- A caller forwards its array and scalar to a single indexed store.
    The actual scalar domain may be narrower than the callee parameter. -/
theorem forward_iff {a b : Shape} {i : Nat} {da db : Domain}
    (sa : a[i]? = some da) (sb : b[i]? = some db) (actual param : Domain) :
    (check .read a b = .ok ∧ check .read [actual] [param] = .ok ∧
     check .read [actual] [db] = .ok ∧ check .read [actual] [da] = .ok) ↔
    (∀ xs, Accepts a xs → Accepts b xs) ∧
    (∀ v, Reader.Accepts actual v → Reader.Accepts param v) ∧
    (∀ xs, Accepts a xs → ∀ v, Reader.Accepts actual v →
      Accepts b (xs.set i v) ∧ Accepts a (xs.set i v)) := by
  rw [check_iff, check_iff, store_iff sb, store_iff sa]
  constructor
  · rintro ⟨⟨ab, _⟩, ⟨value, _⟩, writeB, writeA⟩
    exact ⟨ab, fun v hv => (value [v] ⟨hv, trivial⟩).1,
      fun xs hx v hv => ⟨writeB xs (ab xs hx) v hv, writeA xs hx v hv⟩⟩
  · rintro ⟨ab, value, post⟩
    refine ⟨⟨ab, by simp⟩, ⟨?_, by simp⟩, ?_, fun xs hx v hv => (post xs hx v hv).2⟩
    · rintro (_ | ⟨v, vs⟩) ok
      · contradiction
      · exact ⟨value _ ok.1, ok.2⟩
    · intro xs hx v hv
      have sampleOk := samples_ok a
      have updated := (post _ sampleOk v hv).1
      exact (set_iff hx sb v).mpr ((set_iff (ab _ sampleOk) sb v).mp updated)


/-- Replacing one slot domain computes exactly the reachable arrays,
    before applying any callee precondition. -/
theorem image_iff {a : Shape} {j : Nat} {d : Domain}
    (slot : a[j]? = some d) (rhs : Domain) (ys : Values) :
    Accepts (a.set j rhs) ys ↔
      ∃ xs v, Accepts a xs ∧ Reader.Accepts rhs v ∧ xs.set j v = ys := by
  induction a generalizing j ys with
  | nil => simp at slot
  | cons head tail ih =>
    cases j with
    | zero =>
      constructor
      · intro h
        cases ys with
        | nil => contradiction
        | cons y ys => exact ⟨sample head :: ys, y, ⟨sample_ok _, h.2⟩, h.1, rfl⟩
      · rintro ⟨(_ | ⟨x, xs⟩), v, hx, hv, rfl⟩
        · contradiction
        · exact ⟨hv, hx.2⟩
    | succ j =>
      constructor
      · intro h
        cases ys with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨xs, v, hx, hv, eq⟩ := (ih slot ys).mp h.2
          exact ⟨y :: xs, v, ⟨h.1, hx⟩, hv, by simp [eq]⟩
      · rintro ⟨(_ | ⟨x, xs⟩), v, hx, hv, rfl⟩
        · contradiction
        · exact ⟨hx.1, (ih slot _).mpr ⟨xs, v, hx.2, hv, rfl⟩⟩

/-- The very same scalar is written in both methods. The caller's
    original contract must hold after each write. -/
theorem prepare_iff {a b : Shape} {j i : Nat} {dj da db : Domain}
    (prep : a[j]? = some dj) (sa : a[i]? = some da) (sb : b[i]? = some db)
    (actual param : Domain) :
    (check .read [actual] [dj] = .ok ∧ check .read (a.set j actual) b = .ok ∧
     check .read [actual] [param] = .ok ∧ check .read [actual] [db] = .ok ∧
     check .read [actual] [da] = .ok) ↔
    (∀ xs, Accepts a xs → ∀ v, Reader.Accepts actual v →
      Accepts a (xs.set j v) ∧ Accepts b (xs.set j v) ∧ Reader.Accepts param v ∧
      Accepts b ((xs.set j v).set i v) ∧ Accepts a ((xs.set j v).set i v)) := by
  rw [store_iff prep, check_iff, check_iff, store_iff sb, store_iff sa]
  constructor
  · rintro ⟨first, ⟨ab, _⟩, ⟨arg, _⟩, wb, wa⟩ xs hx v hv
    have ha := first xs hx v hv
    have hb := ab _ ((image_iff prep actual _).mpr ⟨xs, v, hx, hv, rfl⟩)
    exact ⟨ha, hb, (arg [v] ⟨hv, trivial⟩).1, wb _ hb v hv, wa _ ha v hv⟩
  · intro post
    have single := post _ (samples_ok a)
    refine ⟨fun xs hx v hv => (post xs hx v hv).1, ⟨?_, by simp⟩, ⟨?_, by simp⟩, ?_, ?_⟩
    · intro ys hy
      obtain ⟨xs, v, hx, hv, rfl⟩ := (image_iff prep actual ys).mp hy
      exact (post xs hx v hv).2.1
    · rintro (_ | ⟨v, vs⟩) ok
      · contradiction
      · exact ⟨(single v ok.1).2.2.1, ok.2⟩
    · intro xs hx v hv
      have h := single v hv
      exact (set_iff hx sb v).mpr ((set_iff h.2.1 sb v).mp h.2.2.2.1)
    · intro xs hx v hv
      have h := single v hv
      exact (set_iff hx sa v).mpr ((set_iff h.1 sa v).mp h.2.2.2.2)


private theorem read_slot {a : Shape} {k : Nat} {d : Domain} {xs : Values}
    (slot : a[k]? = some d) (h : Accepts a xs) :
    ∃ w, xs[k]? = some w ∧ Reader.Accepts d w := by
  induction a generalizing k xs with
  | nil => simp at slot
  | cons head tail ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases k with
      | zero =>
        simp at slot
        subst d
        exact ⟨x, rfl, h.1⟩
      | succ k => exact ih (k := k) slot h.2

def commit (xs : List α) (writes : List Nat) (v : α) : List α :=
  writes.foldl (fun ys i => ys.set i v) xs

private theorem read_commit {xs : Values} {k : Nat} (bound : k < xs.length)
    (writes : List Nat) (v : Return) :
    (commit xs writes v)[k]? = if k ∈ writes then some v else xs[k]? := by
  induction writes generalizing xs with
  | nil => simp [commit]
  | cons i rest ih =>
    change (commit (xs.set i v) rest v)[k]? = _
    rw [ih (by simpa using bound)]
    by_cases eq : i = k
    · subst i
      simp [List.getElem?_set_self bound]
    · simp [List.getElem?_set_ne eq, Ne.symm eq]

/-- A read observes the actual argument if either store hit its slot.
    Otherwise all original elements remain possible at that position. -/
theorem observation_iff {a : Shape} {k : Nat} {d : Domain}
    (slot : a[k]? = some d) (writes : List Nat) (actual consumer : Domain) :
    check .read [if k ∈ writes then actual else d] [consumer] = .ok ↔
    ∀ xs, Accepts a xs → ∀ v, Reader.Accepts actual v →
      ∃ w, (commit xs writes v)[k]? = some w ∧ Reader.Accepts consumer w := by
  rw [check_iff]
  constructor
  · intro h xs hx v hv
    obtain ⟨x, eq, good⟩ := read_slot slot hx
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp eq
    rw [read_commit bound, eq]
    by_cases hit : k ∈ writes
    · simp only [if_pos hit] at *
      exact ⟨v, rfl, (h.1 [v] ⟨hv, trivial⟩).1⟩
    · simp only [if_neg hit] at *
      exact ⟨x, rfl, (h.1 [x] ⟨good, trivial⟩).1⟩
  · intro post
    refine ⟨?_, by simp⟩
    rintro (_ | ⟨x, xs⟩) ok
    · contradiction
    have initial := samples_ok a
    obtain ⟨_, eq, _⟩ := read_slot slot initial
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp eq
    refine ⟨?_, ok.2⟩
    by_cases hit : k ∈ writes
    · rw [if_pos hit] at ok
      obtain ⟨w, hw, good⟩ := post _ initial x ok.1
      rw [read_commit bound, if_pos hit] at hw
      exact Option.some.inj hw ▸ good
    · rw [if_neg hit] at ok
      obtain ⟨w, hw, good⟩ := post _ ((set_iff initial slot x).mpr ok.1) _ (sample_ok actual)
      rw [read_commit (by simpa using bound), if_neg hit, List.getElem?_set_self bound] at hw
      exact Option.some.inj hw ▸ good

/-- A consumer observes both the array that remains and the selected
    argument. The contents have arbitrary identity, independent of RBS. -/
structure Effect where
  writes : List Nat
  read : Nat

def deliver (effect : Effect) (xs : List α) (v : α) : List α × Option α :=
  let ys := commit xs effect.writes v
  (ys, ys[effect.read]?)

def tags (n : Nat) (effect : Effect) := deliver effect (List.range n) n

private theorem commit_map (f : α → β) (xs : List α) (v : α) (writes : List Nat) :
    commit (xs.map f) writes (f v) = (commit xs writes v).map f := by
  induction writes generalizing xs with
  | nil => rfl
  | cons i rest ih =>
    change commit ((xs.map f).set i (f v)) rest (f v) = (commit (xs.set i v) rest v).map f
    rw [← List.map_set, ih]

theorem deliver_tags (e : Effect) (xs : List α) (v : α) :
    deliver e xs v =
    Prod.map (List.map (fun i => xs[i]?.getD v)) (Option.map (fun i => xs[i]?.getD v))
      (tags xs.length e) := by
  let f := fun i : Nat => xs[i]?.getD v
  have inputs : (List.range xs.length).map f = xs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [f, hi]
  have value : f xs.length = v := by simp [f]
  have h := commit_map f (List.range xs.length) xs.length e.writes
  rw [inputs, value] at h
  dsimp only [tags, deliver]
  rw [h, List.getElem?_map]
  rfl

theorem tags_iff (n : Nat) (a b : Effect) :
    tags n a = tags n b ↔
      ∀ (α : Type) (xs : List α), xs.length = n → ∀ v, deliver a xs v = deliver b xs v := by
  constructor
  · intro h α xs len v
    rw [deliver_tags a, deliver_tags b, len, h]
  · exact fun h => h Nat (List.range n) (by simp) n


/-- Record every requested store before reporting the final state and
    argument. An observer can distinguish a redundant store even if
    the same element is delivered. -/
def trace (e : Effect) (xs : List α) (v : α) :=
  (e.writes.map fun i => (i, v), deliver e xs v)

theorem trace_iff (n : Nat) (a b : Effect) :
    (a.writes = b.writes ∧ tags n a = tags n b) ↔
      ∀ (α : Type) (xs : List α), xs.length = n → ∀ v, trace a xs v = trace b xs v := by
  constructor
  · rintro ⟨writes, same⟩ α xs len v
    exact Prod.ext (by simp [trace, writes]) ((tags_iff n a b).mp same α xs len v)
  · intro h
    have eq := h Nat (List.range n) (by simp) n
    have indices := congrArg (fun t => t.1.map Prod.fst) eq
    exact ⟨by simpa [trace, List.map_map, Function.comp_def] using indices, congrArg Prod.snd eq⟩


/-- In a writer guarded by raise ArgumentError if value.nil?, the
    exception observes only the writes preceding the guard. -/
structure Guarded where
  normal : Effect
  prefixWrites : List Nat

def guardedRun (g : Guarded) (xs : List (Option α)) (value : Option α) :
    List (Nat × Option α) × List (Option α) × Except Unit (Option (Option α)) :=
  match value with
  | none => (g.prefixWrites.map (·, none), commit xs g.prefixWrites none, .error ())
  | some v =>
    let (events, ys, result) := trace g.normal xs (some v)
    (events, ys, .ok result)

theorem guarded_iff (n : Nat) (nullable : Bool) (a b : Guarded) :
    (a.normal.writes = b.normal.writes ∧ tags n a.normal = tags n b.normal ∧
      (nullable = true → a.prefixWrites = b.prefixWrites)) ↔
    ∀ (α : Type) (xs : List (Option α)), xs.length = n → ∀ v, (v = none → nullable = true) →
      guardedRun a xs v = guardedRun b xs v := by
  constructor
  · rintro ⟨events, normal, prefixEq⟩ α xs len (_ | v) allowed
    · simp [guardedRun, prefixEq (allowed rfl)]
    · have same := (trace_iff n a.normal b.normal).mp ⟨events, normal⟩ _ xs len (some v)
      simp only [guardedRun, same]
  · intro h
    have ok := h Nat ((List.range n).map some) (by simp) (some n) (by simp)
    have writes := congrArg (fun r => r.1.map Prod.fst) ok
    have observed := congrArg (fun r => (r.2.1.map (·.getD n),
      (r.2.2.toOption.join).map (·.getD n))) ok
    refine ⟨by simpa [guardedRun, trace, List.map_map, Function.comp_def] using writes, ?_, ?_⟩
    · simpa [guardedRun, trace, deliver, tags, commit_map, List.getElem?_map,
        List.map_map, Function.comp_def, Except.toOption, Option.map_map] using observed
    · intro allowed
      have err := h Nat ((List.range n).map some) (by simp) none (fun _ => allowed)
      have indices := congrArg (fun r => r.1.map Prod.fst) err
      simpa [guardedRun, List.map_map, Function.comp_def] using indices

/-- The pre-store guard removes precisely nil from the writer input.
    Values refused by the guard never reach this store. -/
theorem guarded_store_iff {shape : Shape} {i : Nat} {d : Domain}
    (slot : shape[i]? = some d) (rhs : Domain) :
    check .read [{ rhs with nullable := false }] [d] = .ok ↔
      ∀ xs, Accepts shape xs → ∀ v, Reader.Accepts rhs v →
        v ≠ .nilValue → Accepts shape (xs.set i v) := by
  rw [store_iff slot]
  constructor
  · intro h xs hx v hv nonnil
    cases v with
    | nilValue => contradiction
    | scalar x => exact h xs hx (.scalar x) hv
  · intro h xs hx v hv
    cases v with
    | nilValue => contradiction
    | scalar x => exact h xs hx (.scalar x) hv (by simp)

def guardFailure (n : Nat) (nullable : Bool) (a b : Guarded) : Option String :=
  if tags n a.normal ≠ tags n b.normal then some "origins"
  else if a.normal.writes ≠ b.normal.writes then some "writes"
  else if nullable = true ∧ a.prefixWrites ≠ b.prefixWrites then some "exception_prefix"
  else none

theorem guardFailure_iff (n : Nat) (nullable : Bool) (a b : Guarded) :
    guardFailure n nullable a b = none ↔
    ∀ (α : Type) (xs : List (Option α)), xs.length = n → ∀ v, (v = none → nullable = true) →
      guardedRun a xs v = guardedRun b xs v := by
  rw [← guarded_iff]
  unfold guardFailure
  grind

/-- Snapshot at entry to ensure, restoration event, and array on exit.
    The first component retains the pending exception or delivery. -/
def unwind (g : Guarded) (slot : Nat) (xs : List (Option α)) (value : Option α) :=
  let pending := guardedRun g xs value
  let saved := xs[slot]?.getD none
  (pending, (slot, saved), pending.2.1.set slot saved)

theorem unwind_iff (n : Nat) (nullable : Bool) (a b : Guarded) (i j : Nat) :
    (guardFailure n nullable a b = none ∧ i = j) ↔
    ∀ (α : Type) (xs : List (Option α)), xs.length = n → ∀ v, (v = none → nullable = true) →
      unwind a i xs v = unwind b j xs v := by
  rw [guardFailure_iff]
  constructor
  · rintro ⟨h, rfl⟩ α xs len v hv
    simp only [unwind, h α xs len v hv]
  · intro h
    refine ⟨fun α xs len v hv => congrArg Prod.fst (h α xs len v hv), ?_⟩
    exact congrArg (fun r => r.2.1.1) (h Nat (List.replicate n none) (by simp) (some 0) (by simp))

private theorem commit_length (xs : List α) (writes : List Nat) (v : α) :
    (commit xs writes v).length = xs.length := by
  induction writes generalizing xs with
  | nil => rfl
  | cons i rest ih =>
    change (commit (xs.set i v) rest v).length = _
    rw [ih, List.length_set]

theorem restored_slot (g : Guarded) (xs : List (Option α)) (v : Option α) (i : Nat)
    (bound : i < xs.length) : (unwind g i xs v).2.2[i]? = xs[i]? := by
  have len : (guardedRun g xs v).2.1.length = xs.length := by
    cases v <;> simp [guardedRun, trace, deliver, commit_length]
  dsimp only [unwind]
  rw [List.getElem?_set_self (by rw [len]; exact bound)]
  simp [bound]

theorem restore_contract {a : Shape} {xs ys : Values} {i : Nat} {d : Domain}
    (slot : a[i]? = some d) (initial : Accepts a xs) (pending : Accepts a ys) :
    Accepts a (ys.set i (xs[i]?.getD .nilValue)) := by
  obtain ⟨x, hx, ok⟩ := read_slot slot initial
  rw [hx]
  exact (set_iff pending slot x).mpr ok

/-- The consumer may mutate the shared array and external state and
    either return or raise. A guard error bypasses the consumer. -/
abbrev Consumer (α σ ε β : Type) :=
  List (Option α) → Option α → σ → List (Option α) × σ × Except ε β

def pendingConsumer (g : Guarded) (xs : List (Option α)) (v : Option α)
    (send : Consumer α σ ε β) (s : σ) :
    List (Option α) × σ × Except (Option ε) β :=
  let (_, ys, result) := guardedRun g xs v
  match result with
  | .error _ => (ys, s, .error none)
  | .ok arg =>
    let (zs, t, outcome) := send ys (arg.getD none) s
    (zs, t, match outcome with
      | .ok b => .ok b
      | .error e => .error (some e))

def withConsumer (g : Guarded) (slot : Nat) (xs : List (Option α)) (v : Option α)
    (send : Consumer α σ ε β) (s : σ) :=
  let (ys, t, outcome) := pendingConsumer g xs v send s
  (ys.set slot (xs[slot]?.getD none), t, outcome)

theorem same_consumer {a b : Guarded} {i j : Nat} {n : Nat} {nullable : Bool}
    (ok : guardFailure n nullable a b = none) (same : i = j)
    (xs : List (Option α)) (len : xs.length = n) (v : Option α) (allowed : v = none → nullable = true)
    (send : Consumer α σ ε β) (s : σ) :
    withConsumer a i xs v send s = withConsumer b j xs v send s := by
  have h := (guardFailure_iff ..).mp ok α xs len v allowed
  simp only [withConsumer, pendingConsumer, h, same]

theorem bypass_consumer (a : Guarded) (xs : List (Option α))
    (send : Consumer α σ ε β) (s : σ) :
    pendingConsumer a xs none send s = (commit xs a.prefixWrites none, s, .error none) := rfl

theorem consumer_raised {a : Guarded} {slot : Nat} {xs : List (Option α)}
    {v : α} {send : Consumer α σ ε β} {s t : σ} {ys : List (Option α)} {e : ε}
    (raised : send (commit xs a.normal.writes (some v))
      ((commit xs a.normal.writes (some v))[a.normal.read]?.getD none) s = (ys, t, .error e))
    (bound : slot < ys.length) :
    withConsumer a slot xs (some v) send s =
      (ys.set slot (xs[slot]?.getD none), t, .error (some e)) ∧
    (withConsumer a slot xs (some v) send s).1[slot]? = some (xs[slot]?.getD none) := by
  simp [withConsumer, pendingConsumer, guardedRun, trace, deliver, raised, List.getElem?_set_self bound]

/-- When restoration itself raises, Ruby replaces the pending exit.
    If there was a pending exception it is the cause of FrozenError. -/
inductive Exit (ε β : Type) where
  | completed (outcome : Except (Option ε) β)
  | frozen (cause : Option (Option ε))

def finish (slot : Nat) (saved : Option α) (frozen : Bool)
    (ys : List (Option α)) (outcome : Except (Option ε) β) :
    List (Option α) × Exit ε β :=
  if frozen then
    (ys, .frozen (match outcome with | .ok _ => none | .error e => some e))
  else (ys.set slot saved, .completed outcome)

def cleanupRun (g : Guarded) (slot : Nat) (xs : List (Option α)) (v : Option α)
    (send : Consumer α σ ε β) (s : σ) (frozen : σ → Bool) :=
  let (ys, t, outcome) := pendingConsumer g xs v send s
  (t, finish slot (xs[slot]?.getD none) (frozen t) ys outcome)

theorem same_cleanup {a b : Guarded} {i j : Nat} {n : Nat} {nullable : Bool}
    (ok : guardFailure n nullable a b = none) (same : i = j)
    (xs : List (Option α)) (len : xs.length = n) (v : Option α) (allowed : v = none → nullable = true)
    (send : Consumer α σ ε β) (s : σ) (frozen : σ → Bool) :
    cleanupRun a i xs v send s frozen = cleanupRun b j xs v send s frozen := by
  have h := (guardFailure_iff ..).mp ok α xs len v allowed
  simp only [cleanupRun, pendingConsumer, h, same]

theorem frozen_exit {a : Guarded} {slot : Nat} {xs : List (Option α)}
    {v : α} {send : Consumer α σ ε β} {s t : σ} {ys : List (Option α)} {frozen : σ → Bool}
    {out : Except ε β}
    (sent : send (commit xs a.normal.writes (some v))
      ((commit xs a.normal.writes (some v))[a.normal.read]?.getD none) s = (ys, t, out))
    (blocked : frozen t = true) :
    cleanupRun a slot xs (some v) send s frozen =
      (t, ys, .frozen (match out with | .ok _ => none | .error e => some (some e))) := by
  cases out <;> simp [cleanupRun, pendingConsumer, guardedRun, trace, deliver, finish, sent, blocked]

end Rbs.Tuple
