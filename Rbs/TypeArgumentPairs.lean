/-! Each row associates an independently identified call site with
the ordered type arguments the checker read at that site. An absent
row means that no explicit type application was observed. -/
namespace Rbs.TypeArgumentPairs

abbrev Entries := List (String × List String)

def keys (rows : Entries) := rows.map Prod.fst

def arguments (rows : Entries) := rows.map Prod.snd

inductive Result where
  | preserved
  | ambiguous
  | different (site : String) (before after : Option (List String))
  deriving DecidableEq

def unique (before after : Entries) := (keys before).Nodup ∧ (keys after).Nodup

def firstDifference (before after : Entries) :=
  (keys before ++ keys after).find? fun site => decide (before.lookup site ≠ after.lookup site)

def compare (before after : Entries) : Result :=
  if (keys before).Nodup ∧ (keys after).Nodup then
    match firstDifference before after with
    | none => .preserved
    | some site => .different site (before.lookup site) (after.lookup site)
  else
    .ambiguous

private theorem absent (rows : Entries) (site : String) (missing : site ∉ keys rows) :
    rows.lookup site = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair hp
  simp only [bne_iff_ne]
  intro equal
  exact missing (List.mem_map.mpr ⟨pair, hp, equal.symm⟩)

theorem no_difference_iff (before after : Entries) :
    firstDifference before after = none ↔ ∀ site, before.lookup site = after.lookup site := by
  rw [firstDifference, List.find?_eq_none]
  constructor
  · intro same site
    by_cases found : site ∈ keys before ++ keys after
    · simpa using same site found
    · have old : site ∉ keys before := fun h => found (List.mem_append_left _ h)
      have new : site ∉ keys after := fun h => found (List.mem_append_right _ h)
      rw [absent before site old, absent after site new]
  · intro same site _
    simp [same site]

theorem preserved_iff (before after : Entries) :
    compare before after = .preserved ↔ unique before after ∧
      ∀ site, before.lookup site = after.lookup site := by
  simp only [compare, unique]
  split <;> rename_i valid
  · cases result : firstDifference before after with
    | none => simp [valid, (no_difference_iff ..).mp result]
    | some site =>
      have different : ¬∀ k, before.lookup k = after.lookup k := by
        rw [← no_difference_iff, result]
        simp
      simp [valid, different]
  · simp [valid]

theorem difference_sound (before after : Entries) (site : String) (old new : Option (List String))
    (checked : compare before after = .different site old new) :
    unique before after ∧ before.lookup site = old ∧ after.lookup site = new ∧ old ≠ new := by
  unfold compare at checked
  split at checked <;> rename_i valid
  · cases diff : firstDifference before after with
    | none => simp [diff] at checked
    | some found =>
      simp [diff] at checked
      obtain ⟨rfl, rfl, rfl⟩ := checked
      have bad := List.find?_some diff
      exact ⟨valid, rfl, rfl, by simpa using bad⟩
  · simp at checked

/-- Projections with a common, validated order retain the pairing.
    Comparing the keys and argument lists under independent orders lacks
    the hypotheses of this theorem. -/
theorem common_order (before after : Entries)
    (sameKeys : keys before = keys after) (sameArguments : arguments before = arguments after) :
    before = after := by
  induction before generalizing after with
  | nil =>
    cases after <;> simp_all [keys]
  | cons b rest ih =>
    cases after with
    | nil => simp [keys] at sameKeys
    | cons a tail =>
      simp [keys] at sameKeys
      simp [arguments] at sameArguments
      have head : b = a := Prod.ext sameKeys.1 sameArguments.1
      rw [head, ih _ sameKeys.2 sameArguments.2]

end Rbs.TypeArgumentPairs
