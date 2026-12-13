import Rbs.IndexExtraction

namespace Rbs.IndexOrder

inductive Event where
  | receiver
  | offset
  deriving DecidableEq, BEq

inductive Receiver where
  | literal
  | recorded

structure Observation where
  text : List Char
  events : List Event
  deriving DecidableEq

def receiverState : Receiver → List Event → List Event
  | .literal, state => state
  | .recorded, state => state ++ [.receiver]

def offset : List Event → IndexExtraction.Argument × List Event
  | state =>
    let stop := if state.contains .receiver then 2 else 1
    (.range 0 stop, state ++ [.offset])

def original (mode : Receiver) (state : List Event) : Observation :=
  let (arg, trace) := offset (receiverState mode state)
  ⟨IndexExtraction.evaluate "tea".toList arg, trace⟩

def extracted (mode : Receiver) (state : List Event) : Observation :=
  let (arg, trace) := offset state
  ⟨IndexExtraction.evaluate "tea".toList arg, receiverState mode trace⟩

theorem literal_preserves (state : List Event) :
    original .literal state = extracted .literal state := rfl

theorem recorded_original :
    original .recorded [] = ⟨"te".toList, [.receiver, .offset]⟩ := by decide

theorem recorded_extracted :
    extracted .recorded [] = ⟨"t".toList, [.offset, .receiver]⟩ := by decide

theorem recorded_differs : original .recorded [] ≠ extracted .recorded [] := by decide

end Rbs.IndexOrder
