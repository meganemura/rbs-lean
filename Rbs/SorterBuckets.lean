import Std

/-!
The sorter classifies a member before appending it. Model the resulting
stream of (destination, value) pairs. Uninitialized destinations stop
execution. Empty or missing buckets contribute no elements to a splat.
-/
namespace Rbs.SorterBuckets

abbrev Bag (α : Type) := String → List α
abbrev Events (α : Type) := List (String × α)

def pick (key : String) (events : Events α) : List α :=
  events.filterMap fun (k, v) => if k = key then some v else none

def run (initialized : List String) (bag : Bag α) : Events α → Option (Bag α)
  | [] => some bag
  | (k, x) :: rest =>
    if k ∈ initialized then
      run initialized (fun j => if j = k then bag j ++ [x] else bag j) rest
    else none

def empty : Bag α := fun _ => []

theorem run_iff (initial : List String) (bag out : Bag α) (events : Events α) :
    run initial bag events = some out ↔
      (∀ e ∈ events, e.1 ∈ initial) ∧ ∀ k, out k = bag k ++ pick k events := by
  induction events generalizing bag with
  | nil => simp [run, pick, funext_iff, eq_comm]
  | cons e tail ih =>
    obtain ⟨k, x⟩ := e
    by_cases mem : k ∈ initial
    · simp only [run, if_true, ih, List.forall_mem_cons, mem, true_and]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro j
      by_cases h : j = k
      · subst j
        simp [pick]
      · simp [pick, h, Ne.symm h]
    · simp [run, mem]

def Safe (initial targets : List String) : Prop :=
  ∀ (α : Type) (events : Events α), (∀ e ∈ events, e.1 ∈ targets) →
    ∃ out, run initial empty events = some out

theorem safe_iff (initial targets : List String) :
    Safe initial targets ↔ ∀ k ∈ targets, k ∈ initial := by
  constructor
  · intro h k hk
    obtain ⟨out, success⟩ := h Unit [(k, ())] (by simp [hk])
    exact ((run_iff ..).mp success).1 (k, ()) (by simp)
  · intro h α events routed
    refine ⟨fun k => pick k events, (run_iff ..).mpr ⟨?_, ?_⟩⟩
    · exact fun e mem => h _ (routed e mem)
    · simp [empty]

/-- A new empty bucket has no effect on any previously successful run. -/
theorem extend {initial : List String} {bag out : Bag α} {events : Events α}
    (h : run initial bag events = some out) (newKey : String) :
    run (newKey :: initial) bag events = some out := by
  obtain ⟨keys, eq⟩ := (run_iff ..).mp h
  exact (run_iff ..).mpr ⟨fun e mem => List.mem_cons_of_mem _ (keys e mem), eq⟩

def emit (bag : Bag α) (order : List String) : Events α :=
  order.flatMap fun k => (bag k).map (fun x => (k, x))

private theorem output (bag : Bag α) (order : List String) (key : String)
    (unique : order.Nodup) :
    pick key (emit bag order) = if key ∈ order then bag key else [] := by
  induction order with
  | nil => simp [pick, emit]
  | cons a tail ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp unique
    have head : pick key ((bag a).map (fun x => (a, x))) = if key = a then bag a else [] := by
      by_cases h : key = a
      · subst key
        simp [pick, List.filterMap_map, Function.comp_def]
      · simp [pick, List.filterMap_map, Function.comp_def, h, Ne.symm h]
    have split : pick key (emit bag (a :: tail)) =
        pick key ((bag a).map (fun x => (a, x))) ++ pick key (emit bag tail) := by
      simp [pick, emit]
    rw [split, head, ih nd]
    by_cases h : key = a
    · subst key
      simp [absent]
    · simp [h]

/-- Other buckets may be changed by sorting before being emitted.
Only the observed bucket must retain its contents. -/
theorem delivered {initial order : List String} {out : Bag α} {events : Events α}
    (h : run initial empty events = some out) (key : String) (sorted : Bag α)
    (stable : sorted key = out key) (unique : order.Nodup) (present : key ∈ order) :
    pick key (emit sorted order) = pick key events := by
  rw [output _ _ _ unique, if_pos present, stable, ((run_iff ..).mp h).2 key]
  simp [empty]

end Rbs.SorterBuckets
