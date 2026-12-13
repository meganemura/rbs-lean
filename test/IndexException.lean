import Rbs.IndexException

open Rbs.IndexException

example : original .literal [] = ⟨.ok "t".toList, [.offset]⟩ := by decide
example : extracted .literal [] = ⟨.ok "t".toList, [.offset]⟩ := by decide
example (state : List Event) : original .literal state = extracted .literal state :=
  literal_preserves state

example : original .failing [] = ⟨.raised .missingReceiver, [.receiver]⟩ :=
  failing_original

example : extracted .failing [] = ⟨.raised .missingReceiver, [.offset, .receiver]⟩ :=
  failing_extracted

example (state : List Event) :
    (original .failing state).outcome = (extracted .failing state).outcome :=
  failing_same_outcome state

example (state : List Event) :
    (original .failing state).events ≠ (extracted .failing state).events :=
  failing_events_differ state

example (state : List Event) :
    original .failing state ≠ extracted .failing state :=
  failing_differs state
