import Rbs.TypeArgumentInventory

/-! A selector pairing has to keep the selector's bytes. The same type
arguments and the same Ruby result do not make `pick` and `saved` one
selector. -/
namespace Rbs.TypeArgumentSpelling

inductive Verdict where
  | preserved
  | spelling
  | arguments
  deriving DecidableEq, Repr

def judge (oldSlice newSlice : List UInt8) (oldArgs newArgs : Option (List String)) : Verdict :=
  if oldSlice != newSlice then
    .spelling
  else if oldArgs != newArgs then
    .arguments
  else
    .preserved

theorem different_slice (old new : List UInt8) (args : Option (List String))
    (diff : (old != new) = true) : judge old new args args = .spelling := by
  simp [judge, diff]

theorem same_slice (bytes : List UInt8) (args : Option (List String)) :
    judge bytes bytes args args = .preserved := by
  simp [judge]

def spelling (text : String) : List UInt8 := text.toUTF8.data.toList

theorem pick_to_saved :
    judge (spelling "pick") (spelling "saved") (some ["String"]) (some ["String"]) = .spelling := by
  decide

theorem pick_kept :
    judge (spelling "pick") (spelling "pick") (some ["String"]) (some ["String"]) = .preserved := by
  decide

end Rbs.TypeArgumentSpelling
