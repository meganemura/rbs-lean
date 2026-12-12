/-! Model the ownership of an explicit type annotation after Ruby syntax
has been projected to eligible method selectors and their AST paths.
A selected node consumes that comment for its subtree. Sibling branches
can independently select the same comment. -/
namespace Rbs.TypeArgumentOwner

structure Selector where
  site : String
  path : List Nat
  line : Nat

def above (outer inner : List Nat) : Bool :=
  decide (outer.length < inner.length ∧ inner.take outer.length = outer)

def onLine (line : Nat) (sites : List Selector) :=
  sites.filter fun site => site.line == line

def owners (line : Nat) (sites : List Selector) :=
  let candidates := onLine line sites
  candidates.filter fun site => !(candidates.any fun outer => above outer.path site.path)

theorem owns_iff (line : Nat) (sites : List Selector) (site : Selector) :
    site ∈ owners line sites ↔
      site ∈ sites ∧ site.line = line ∧
      ∀ outer ∈ sites, outer.line = line → above outer.path site.path = false := by
  simp only [owners, onLine, List.mem_filter, beq_iff_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.any_eq_false]
  constructor
  · rintro ⟨⟨mem, atLine⟩, unblocked⟩
    exact ⟨mem, atLine, fun outer ho hl => by simpa using unblocked outer ⟨ho, hl⟩⟩
  · rintro ⟨mem, atLine, unblocked⟩
    exact ⟨⟨mem, atLine⟩, fun outer ⟨ho, hl⟩ => by simpa using unblocked outer ho hl⟩

theorem descendant_hidden (line : Nat) (sites : List Selector) (outer inner : Selector)
    (mem : outer ∈ sites) (atLine : outer.line = line) (ancestor : above outer.path inner.path = true) :
    inner ∉ owners line sites := by
  intro attached
  have hidden := ((owns_iff ..).mp attached).2.2 outer mem atLine
  simp [ancestor] at hidden

theorem unmatched (line : Nat) (sites : List Selector) (miss : ∀ s ∈ sites, s.line ≠ line) :
    owners line sites = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro site attached
  obtain ⟨mem, atLine, _⟩ := (owns_iff ..).mp attached
  exact miss site mem atLine

def names (line : Nat) (sites : List Selector) := (owners line sites).map Selector.site

def preserves (a b : Nat) (before after : List Selector) :=
  decide (names a before = names b after)

/-- Assuming extraction candidates each site name across the edit, the
    check compares the entire attachment list, including its length. -/
theorem preserves_iff (a b : Nat) (before after : List Selector) :
    preserves a b before after = true ↔
      (owners a before).length = (owners b after).length ∧
      ∀ i : Nat, (names a before)[i]? = (names b after)[i]? := by
  rw [preserves, decide_eq_true_eq]
  constructor
  · intro same
    exact ⟨by simpa [names] using congrArg List.length same, fun i => by rw [same]⟩
  · rintro ⟨_, entries⟩
    exact List.ext_getElem? entries

end Rbs.TypeArgumentOwner
