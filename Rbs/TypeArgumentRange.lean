import Rbs.TypeArgumentHeader

/-! Steep only considers comments within a visited expression's
source range. A heredoc interpolation can have a selector after the
end of an enclosing expression's projected range. -/
namespace Rbs.TypeArgumentRange
open TypeArgumentOwner

structure Frame where
  path : List Nat
  first : Nat
  last : Nat

def encloses (frame : Frame) (site : Selector) : Bool :=
  site.path.take frame.path.length == frame.path

def contains (frame : Frame) (line : Nat) : Bool :=
  decide (frame.first ≤ line ∧ line ≤ frame.last)

def blocks (frame : Frame) (site : Selector) :=
  encloses frame site && !(contains frame site.line)

def eligible (frames : List Frame) (sites : List Selector) :=
  sites.filter fun site => !(frames.any fun frame => blocks frame site)

theorem eligible_iff (frames : List Frame) (sites : List Selector) (site : Selector) :
    site ∈ eligible frames sites ↔ site ∈ sites ∧
      ∀ frame ∈ frames, encloses frame site = true → contains frame site.line = true := by
  simp only [eligible, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
    blocks, Bool.and_eq_true]
  simp

theorem past_end (frames : List Frame) (sites : List Selector) (frame : Frame) (site : Selector)
    (present : frame ∈ frames) (enclosed : encloses frame site = true)
    (past : frame.last < site.line) :
    site ∉ eligible frames sites := by
  intro member
  have inside := ((eligible_iff ..).mp member).2 frame present enclosed
  simp [contains] at inside
  omega

theorem header_commute (scopes : List TypeArgumentHeader.Scope) (frames : List Frame)
    (sites : List Selector) :
    eligible frames (TypeArgumentHeader.eligible scopes sites) =
      TypeArgumentHeader.eligible scopes (eligible frames sites) := by
  simp [eligible, TypeArgumentHeader.eligible, List.filter_filter, Bool.and_comm]

theorem factory_commute (guards : List TypeArgumentGuard.Factory) (frames : List Frame)
    (sites : List Selector) :
    eligible frames (TypeArgumentGuard.eligible guards sites) =
      TypeArgumentGuard.eligible guards (eligible frames sites) := by
  simp [eligible, TypeArgumentGuard.eligible, List.filter_filter, Bool.and_comm]

end Rbs.TypeArgumentRange
