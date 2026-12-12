/-! One-argument projection of the four observed String#[] overloads.
A clause must cover the whole observed argument domain. The four
clauses share their declared result. -/
namespace Rbs.IndexOverload

inductive Kind where
  | index
  | range
  | regexp
  | substring
  deriving DecidableEq

def candidates : List Kind := [.index, .range, .regexp, .substring]

def accepts (kind : Kind) (inputs : List Kind) : Bool :=
  !inputs.isEmpty && inputs.all (· == kind)

def select (inputs : List Kind) : Option Kind :=
  candidates.find? (fun kind => accepts kind inputs)

inductive Result where
  | stringOrNil
  | untyped
  deriving DecidableEq

def result : Option Kind → Result
  | some _ => .stringOrNil
  | none => .untyped

theorem selected_argument (inputs : List Kind) (kind : Kind) (input : Kind)
    (h : select inputs = some kind) (present : input ∈ inputs) :
    input = kind := by
  unfold select at h
  have matched := List.find?_some (p := fun candidate => accepts candidate inputs) h
  simp only [accepts, Bool.and_eq_true] at matched
  exact beq_iff_eq.mp (List.all_eq_true.mp matched.2 input present)

theorem mixed_rejected (inputs : List Kind) (one : Kind) (two : Kind)
    (different : one ≠ two) (first : one ∈ inputs) (second : two ∈ inputs) :
    select inputs = none := by
  cases found : select inputs with
  | none => rfl
  | some kind =>
    have a := selected_argument inputs kind one found first
    have b := selected_argument inputs kind two found second
    exact False.elim (different (a.trans b.symm))

theorem same_declared_result (first second : List Kind) (left right : Kind)
    (h₁ : select first = some left) (h₂ : select second = some right) :
    result (select first) = result (select second) := by
  simp [result, h₁, h₂]

end Rbs.IndexOverload
