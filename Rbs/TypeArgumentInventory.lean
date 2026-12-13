/-! A shared inventory of the calls two programs make, and which
site identity on one program is the same call as which site on the
other. An omission is a call that was made and had no explicit type
arguments. It belongs to that program. Copying it onto a different
program, or leaving a call out of the pairing, is not preservation. -/
namespace Rbs.TypeArgumentInventory

abbrev Row := String × Option (List String)
abbrev Link := String × String

def lefts (links : List Link) : List String := links.map Prod.fst

def rights (links : List Link) : List String := links.map Prod.snd

/-- A call the program makes does not appear on its side of the pairing. -/
def dropped (calls names : List String) : Bool :=
  calls.any fun c => !names.contains c

/-- The paired names are exactly the calls, each once. -/
def bijection (calls names : List String) : Bool :=
  decide (calls.Nodup) && decide (names.Perm calls)

/-- `none` is an omission: the call has no explicit type arguments. -/
def arguments (rows : List Row) (site : String) : Option (List String) :=
  (rows.lookup site).join

def firstDifference (links : List Link) (before after : List Row) : Option Link :=
  links.find? fun (b, a) => decide (arguments before b ≠ arguments after a)

inductive Verdict where
  | preserved
  | coverage
  | correspondence
  | different (beforeSite afterSite : String) (old new : Option (List String))
  deriving DecidableEq, Repr

def judge (beforeCalls afterCalls : List String) (links : List Link)
    (before after : List Row) : Verdict :=
  if dropped beforeCalls (lefts links) = true ∨ dropped afterCalls (rights links) = true then
    .coverage
  else if bijection beforeCalls (lefts links) = false ∨ bijection afterCalls (rights links) = false then
    .correspondence
  else
    match firstDifference links before after with
    | none => .preserved
    | some (b, a) => .different b a (arguments before b) (arguments after a)

theorem bijection_complete (calls names : List String) (h : bijection calls names = true) :
    dropped calls names = false := by
  simp only [bijection, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, perm⟩ := h
  simp only [dropped, List.any_eq_false]
  intro c hc
  have mem : c ∈ names := perm.mem_iff.mpr hc
  have seen : names.contains c = true := List.contains_iff.mpr mem
  rw [seen]
  decide

theorem no_difference_iff (links : List Link) (before after : List Row) :
    firstDifference links before after = none ↔
      ∀ b a, (b, a) ∈ links → arguments before b = arguments after a := by
  rw [firstDifference, List.find?_eq_none]
  constructor
  · intro same b a linked
    have closed : decide (arguments before b ≠ arguments after a) = false := by
      simpa using same (b, a) linked
    simpa using closed
  · intro same link linked
    obtain ⟨b, a⟩ := link
    simp [same b a linked]

theorem preserved_iff (beforeCalls afterCalls : List String) (links : List Link)
    (before after : List Row) :
    judge beforeCalls afterCalls links before after = .preserved ↔
      dropped beforeCalls (lefts links) = false ∧ dropped afterCalls (rights links) = false ∧
        bijection beforeCalls (lefts links) = true ∧ bijection afterCalls (rights links) = true ∧
        ∀ b a, (b, a) ∈ links → arguments before b = arguments after a := by
  constructor
  · intro eq
    have d1 : dropped beforeCalls (lefts links) = false := by
      cases hd : dropped beforeCalls (lefts links) with
      | false => rfl
      | true => simp [judge, hd] at eq
    have d2 : dropped afterCalls (rights links) = false := by
      cases hd : dropped afterCalls (rights links) with
      | false => rfl
      | true => simp [judge, d1, hd] at eq
    have b1 : bijection beforeCalls (lefts links) = true := by
      cases hb : bijection beforeCalls (lefts links) with
      | true => rfl
      | false => simp [judge, d1, d2, hb] at eq
    have b2 : bijection afterCalls (rights links) = true := by
      cases hb : bijection afterCalls (rights links) with
      | true => rfl
      | false => simp [judge, d1, d2, b1, hb] at eq
    have diff : firstDifference links before after = none := by
      cases hd : firstDifference links before after with
      | none => rfl
      | some _ => simp [judge, d1, d2, b1, b2, hd] at eq
    exact ⟨d1, d2, b1, b2, (no_difference_iff links before after).mp diff⟩
  · rintro ⟨d1, d2, b1, b2, same⟩
    have diff : firstDifference links before after = none :=
      (no_difference_iff links before after).mpr same
    simp [judge, d1, d2, b1, b2, diff]

/-- A call one program makes, and the pairing does not name, is a coverage failure. -/
theorem dropped_call (beforeCalls afterCalls : List String) (links : List Link)
    (before after : List Row) (call : String)
    (made : call ∈ afterCalls) (missing : call ∉ rights links) :
    judge beforeCalls afterCalls links before after = .coverage := by
  have gap : dropped afterCalls (rights links) = true := by
    simp only [dropped, List.any_eq_true]
    refine ⟨call, made, ?_⟩
    have absent : (rights links).contains call = false := by
      cases hc : (rights links).contains call with
      | false => rfl
      | true => exact absurd (List.contains_iff.mp hc) missing
    rw [absent]
    decide
  simp [judge, gap]

def roundCalls : List String := ["use", "pick"]

def roundLinks : List Link := [("use", "use"), ("pick", "pick")]

def roundRows : List Row := [("use", some ["Symbol"]), ("pick", some ["String"])]

def reusedRows : List Row := [("use", some ["Symbol"]), ("pick", none)]

def otherCalls : List String := ["use", "keep"]

def crossedLinks : List Link := [("use", "pick"), ("pick", "use"), ("use", "use")]

theorem round_preserved :
    judge roundCalls roundCalls roundLinks roundRows roundRows = .preserved := by
  decide

theorem dropped_pick :
    judge roundCalls roundCalls [("use", "use")] roundRows roundRows = .coverage := by
  decide

theorem reused_pick :
    judge roundCalls roundCalls roundLinks roundRows reusedRows =
      .different "pick" "pick" (some ["String"]) none := by
  decide

theorem other_program :
    judge roundCalls otherCalls roundLinks roundRows roundRows = .coverage := by
  decide

theorem crossed_identities :
    judge roundCalls roundCalls crossedLinks roundRows roundRows = .correspondence := by
  decide

end Rbs.TypeArgumentInventory
