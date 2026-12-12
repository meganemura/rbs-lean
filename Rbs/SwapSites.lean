import Std

/-!
Compare a whole source file with the outcomes of exchanging two spans
at each supplied site. Exchanges preserve a site's combined length even
when the two slots have different lengths. Sites are provided in source
order, with all intervening text retained.
-/
namespace Rbs.SwapSites

abbrev Text := List Char

structure Site where
  leading : Text
  left : Text
  separator : Text
  right : Text
  allowed : List Bool

def emit (s : Site) (move : Bool) : Text :=
  s.leading ++ (if move then s.right else s.left) ++ s.separator ++
    (if move then s.left else s.right)

theorem width (s : Site) (move : Bool) :
    (emit s false).length = (emit s move).length := by
  cases move <;> simp [emit] <;> omega

def utf8 (text : Text) : List UInt8 := text.flatMap String.utf8EncodeChar

/-- Exchanging slots preserves the byte boundary of the entire site,
    even when the slots have different UTF-8 widths. -/
theorem byte_width (s : Site) (move : Bool) :
    (utf8 (emit s false)).length = (utf8 (emit s move)).length := by
  cases move <;> simp [utf8, emit, List.flatMap_append] <;> omega

theorem byte_split (s : Site) (move : Bool) (tail : Text) :
    let n := (utf8 (emit s false)).length
    let bytes := utf8 (emit s move ++ tail)
    bytes.take n = utf8 (emit s move) ∧ bytes.drop n = utf8 tail := by
  dsimp only
  rw [byte_width s move]
  have bytes : utf8 (emit s move ++ tail) = utf8 (emit s move) ++ utf8 tail := by
    simp [utf8, List.flatMap_append]
  rw [bytes, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

def original (sites : List Site) (tail : Text) :=
  sites.flatMap (fun s => emit s false) ++ tail

/-- Reference semantics. Build every complete permitted file, with its
corresponding list of operations. -/
def enumerate (tail : Text) : List Site → List (List Bool × Text)
  | [] => [([], tail)]
  | s :: ss => s.allowed.flatMap fun move =>
      (enumerate tail ss).map fun pair => (move :: pair.1, emit s move ++ pair.2)

/-- The optimized procedure never materializes a product. An unmatched
suffix contributes a site with no permitted choice. -/
def scan (tail : Text) : List Site → Text → List (List Bool)
  | [], actual => if actual = tail then [] else [[]]
  | s :: ss, actual =>
    let n := (emit s false).length
    (s.allowed.filter fun move => emit s move = actual.take n) :: scan tail ss (actual.drop n)

def expand : List (List Bool) → List (List Bool)
  | [] => [[]]
  | choices :: rest => choices.flatMap fun x => (expand rest).map (x :: ·)

theorem expand_cons (choices : List Bool) (rest : List (List Bool)) (b : Bool) (bs : List Bool) :
    b :: bs ∈ expand (choices :: rest) ↔ b ∈ choices ∧ bs ∈ expand rest := by
  simp [expand, List.mem_flatMap, List.mem_map]

private theorem enumerate_cons (tail : Text) (s : Site) (ss : List Site) (b : Bool)
    (bs : List Bool) (actual : Text) :
    (b :: bs, actual) ∈ enumerate tail (s :: ss) ↔
    b ∈ s.allowed ∧ ∃ rest, (bs, rest) ∈ enumerate tail ss ∧ emit s b ++ rest = actual := by
  simp [enumerate, List.mem_flatMap, List.mem_map, Prod.exists, and_assoc, and_left_comm, and_comm]

/-- Per-site matching preserves exactly the same complete operation lists
as whole-file enumeration, including ambiguous equal arguments. -/
theorem scan_iff (tail : Text) (ss : List Site) (actual : Text) (moves : List Bool) :
    moves ∈ expand (scan tail ss actual) ↔ (moves, actual) ∈ enumerate tail ss := by
  induction ss generalizing moves actual with
  | nil =>
    simp only [scan]
    split <;> simp_all [expand, enumerate]
  | cons s ss ih =>
    cases moves with
    | nil => simp [expand, scan, enumerate, List.mem_flatMap, List.mem_map]
    | cons b bs =>
      rw [scan, expand_cons, List.mem_filter, decide_eq_true_eq, ih, enumerate_cons]
      constructor
      · rintro ⟨⟨allowed, matchPrefix⟩, suffix⟩
        exact ⟨allowed, _, suffix, by rw [matchPrefix, List.take_append_drop]⟩
      · rintro ⟨allowed, rest, suffix, rfl⟩
        rw [width s b, List.take_left, List.drop_left]
        exact ⟨⟨allowed, rfl⟩, suffix⟩

theorem feasible_iff (plans : List (List Bool)) :
    plans.all (fun choices => !choices.isEmpty) = true ↔ ∃ moves, moves ∈ expand plans := by
  induction plans with
  | nil => simp [expand]
  | cons choices rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨nonempty, bs, h⟩
      cases choices with
      | nil => contradiction
      | cons b more => exact ⟨b :: bs, (expand_cons ..).mpr ⟨by simp, h⟩⟩
    · rintro ⟨moves, h⟩
      cases moves with
      | nil => simp [expand, List.mem_flatMap, List.mem_map] at h
      | cons b bs =>
        obtain ⟨mem, rest⟩ := (expand_cons ..).mp h
        exact ⟨by cases choices <;> simp_all, bs, rest⟩

def check (sites : List Site) (tail before after : Text) : Option (List (List Bool)) :=
  let plans := scan tail sites after
  if original sites tail = before ∧ plans.all (fun choices => !choices.isEmpty) then some plans else none

theorem check_iff (sites : List Site) (tail before after : Text) :
    (check sites tail before after).isSome = true ↔
      original sites tail = before ∧ ∃ moves, (moves, after) ∈ enumerate tail sites := by
  have eq := feasible_iff (scan tail sites after)
  simp only [scan_iff] at eq
  rw [← eq]
  simp [check]

theorem choices_iff {sites : List Site} {tail before after : Text} {plans : List (List Bool)}
    (accepted : check sites tail before after = some plans) (moves : List Bool) :
    moves ∈ expand plans ↔ (moves, after) ∈ enumerate tail sites := by
  simp only [check] at accepted
  split at accepted
  · cases accepted
    exact scan_iff ..
  · contradiction

end Rbs.SwapSites
