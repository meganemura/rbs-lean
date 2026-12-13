import Rbs.EditTransport

/-! Direct constant location queries with inheritance disabled.
The source inventory supplies the canonical owner and the token of every
possible definition. Multiple definitions leave the selection unresolved. -/
namespace Rbs.ConstantLocation

open Rbs.EditTransport

structure Query where
  owner : String
  name : String
  deriving DecidableEq

structure Declaration where
  key : Query
  file : String
  offset : Nat
  width : Nat
  deriving DecidableEq

inductive Selection where
  | missing
  | ambiguous
  | found (site : Declaration)
  deriving DecidableEq

def direct (inventory : List Declaration) (query : Query) : Selection :=
  match inventory.filter (fun entry => decide (entry.key = query)) with
  | [] => .missing
  | [entry] => .found entry
  | _ => .ambiguous

def observe (inventory : List Declaration) (query : Query) (files : String → List UInt8) :
    Option (String × Nat) :=
  match direct inventory query with
  | .found site => some (site.file, sourceLine (files site.file) site.offset)
  | _ => none

theorem direct_ignores_unrelated (inventory additional : List Declaration) (query : Query)
    (unrelated : ∀ entry ∈ additional, entry.key ≠ query) :
    direct (inventory ++ additional) query = direct inventory query := by
  have absent : additional.filter (fun entry => decide (entry.key = query)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry contained
    simp [unrelated entry contained]
  simp [direct, List.filter_append, absent]

/-- A direct lookup keeps both observed components when the uniquely
    selected source token stays in its file and keeps its line. -/
theorem direct_transport_preserves_location
    (oldInventory newInventory : List Declaration) (query : Query)
    (oldFiles newFiles : String → List UInt8) (edit : Replacement) (old new : Declaration)
    (oldSelected : direct oldInventory query = .found old)
    (newSelected : direct newInventory query = .found new)
    (sameFile : old.file = new.file)
    (oldBytes : oldFiles old.file = before edit)
    (newBytes : newFiles new.file = after edit)
    (transported : transport edit old.offset old.width = some new.offset)
    (stable : old.offset + old.width ≤ edit.keptBefore.length ∨
      newlineCount edit.inserted = newlineCount edit.removed) :
    observe oldInventory query oldFiles = observe newInventory query newFiles := by
  have delta := sourceLine_transport_delta edit old.offset old.width new.offset transported
  have equal : sourceLine (after edit) new.offset = sourceLine (before edit) old.offset := by
    rcases stable with fits | balanced
    · simpa [fits] using delta
    · exact transport_preserves_source_line edit old.offset old.width new.offset transported balanced
  simp only [observe, oldSelected, newSelected, oldBytes, newBytes]
  rw [sameFile, equal]

end Rbs.ConstantLocation
