import Rbs.IndexExtraction

/-! Evaluation order and early-exception preservation for expression extraction.
Abstractly, extracting an operand ahead of its predecessor preserves the
resulting value, exception, and trace whenever the predecessor is pure and
non-failing. On the concrete Tray fixture, a failing receiver raises the same
exception before and after a forced extraction, yet the forced edit runs the
extracted offset first and changes the recorded event trace. -/
namespace Rbs.IndexException

inductive Outcome (α ε : Type) where
  | ok (value : α)
  | raised (error : ε)
  deriving DecidableEq

def evalOriginal {σ ρ α β ε : Type}
    (pre : σ → Outcome ρ ε × σ)
    (arg : σ → Outcome α ε × σ)
    (combine : ρ → α → Outcome β ε)
    (state : σ) : Outcome β ε × σ :=
  match pre state with
  | (.raised err, state₁) => (.raised err, state₁)
  | (.ok receiver, state₁) =>
    match arg state₁ with
    | (.raised err, state₂) => (.raised err, state₂)
    | (.ok operand, state₂) => (combine receiver operand, state₂)

def evalExtracted {σ ρ α β ε : Type}
    (pre : σ → Outcome ρ ε × σ)
    (arg : σ → Outcome α ε × σ)
    (combine : ρ → α → Outcome β ε)
    (state : σ) : Outcome β ε × σ :=
  match arg state with
  | (.raised err, state₁) => (.raised err, state₁)
  | (.ok operand, state₁) =>
    match pre state₁ with
    | (.raised err, state₂) => (.raised err, state₂)
    | (.ok receiver, state₂) => (combine receiver operand, state₂)

theorem pure_predecessor_preserves {σ ρ α β ε : Type}
    (pre : σ → Outcome ρ ε × σ) (value : ρ)
    (hpure : ∀ state, pre state = (.ok value, state))
    (arg : σ → Outcome α ε × σ)
    (combine : ρ → α → Outcome β ε)
    (state : σ) :
    evalOriginal pre arg combine state = evalExtracted pre arg combine state := by
  unfold evalOriginal evalExtracted
  rw [hpure state]
  cases h : arg state with
  | mk out state₁ =>
    cases out with
    | raised err => simp [h]
    | ok operand => simp [h, hpure state₁]

theorem failing_predecessor_skips_operand {σ ρ α β ε : Type}
    (pre : σ → Outcome ρ ε × σ)
    (arg : σ → Outcome α ε × σ)
    (combine : ρ → α → Outcome β ε)
    (state state₁ : σ) (err : ε)
    (hfail : pre state = (.raised err, state₁)) :
    evalOriginal pre arg combine state = (.raised err, state₁) := by
  unfold evalOriginal
  rw [hfail]

theorem failing_predecessor_changes_error {σ ρ α β ε : Type}
    (pre : σ → Outcome ρ ε × σ)
    (arg : σ → Outcome α ε × σ)
    (combine : ρ → α → Outcome β ε)
    (state state₁ state₂ : σ) (err₁ err₂ : ε)
    (hpre : pre state = (.raised err₁, state₁))
    (harg : arg state = (.raised err₂, state₂))
    (hdiff : err₁ ≠ err₂) :
    (evalOriginal pre arg combine state).1 ≠ (evalExtracted pre arg combine state).1 := by
  unfold evalOriginal evalExtracted
  rw [hpre, harg]
  intro heq
  injection heq with h
  exact hdiff h

inductive Event where
  | receiver
  | offset
  deriving DecidableEq, BEq

inductive Error where
  | missingReceiver
  deriving DecidableEq

inductive Receiver where
  | literal
  | failing
  deriving DecidableEq

structure Observation where
  outcome : Outcome (List Char) Error
  events : List Event
  deriving DecidableEq

def evalReceiver : Receiver → List Event → Outcome (List Char) Error × List Event
  | .literal, state => (.ok "tea".toList, state)
  | .failing, state => (.raised .missingReceiver, state ++ [.receiver])

def evalOffset (state : List Event) : Outcome IndexExtraction.Argument Error × List Event :=
  (.ok (.range 0 1), state ++ [.offset])

def combineIndex (text : List Char) (arg : IndexExtraction.Argument) :
    Outcome (List Char) Error :=
  .ok (IndexExtraction.evaluate text arg)

def original (mode : Receiver) (state : List Event) : Observation :=
  let (outcome, events) := evalOriginal (evalReceiver mode) evalOffset combineIndex state
  ⟨outcome, events⟩

def extracted (mode : Receiver) (state : List Event) : Observation :=
  let (outcome, events) := evalExtracted (evalReceiver mode) evalOffset combineIndex state
  ⟨outcome, events⟩

theorem literal_preserves (state : List Event) :
    original .literal state = extracted .literal state := by
  unfold original extracted
  have h := pure_predecessor_preserves (evalReceiver .literal) "tea".toList
    (fun _ => rfl) evalOffset combineIndex state
  rw [h]

theorem failing_original_state (state : List Event) :
    original .failing state = ⟨.raised .missingReceiver, state ++ [.receiver]⟩ := rfl

theorem failing_extracted_state (state : List Event) :
    extracted .failing state = ⟨.raised .missingReceiver, state ++ [.offset, .receiver]⟩ := by
  simp [extracted, evalExtracted, evalOffset, evalReceiver, List.append_assoc]

theorem failing_same_outcome (state : List Event) :
    (original .failing state).outcome = (extracted .failing state).outcome := by
  rw [failing_original_state, failing_extracted_state]

theorem failing_events_differ (state : List Event) :
    (original .failing state).events ≠ (extracted .failing state).events := by
  rw [failing_original_state, failing_extracted_state]
  intro h
  have hlen := congrArg List.length h
  simp at hlen

theorem failing_differs (state : List Event) :
    original .failing state ≠ extracted .failing state := by
  intro h
  exact failing_events_differ state (congrArg Observation.events h)

theorem failing_original :
    original .failing [] = ⟨.raised .missingReceiver, [.receiver]⟩ := by decide

theorem failing_extracted :
    extracted .failing [] = ⟨.raised .missingReceiver, [.offset, .receiver]⟩ := by decide

end Rbs.IndexException
