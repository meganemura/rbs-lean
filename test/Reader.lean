import Rbs.ReaderGuard

open Rbs.Reader

private def draft := Rbs.ScalarExpr.Expr.literal (.string "draft")
private def live := Rbs.ScalarExpr.Expr.literal (.string "live")
private def status : Domain := ⟨false, .union draft live⟩
private def generated : Domain := ⟨false, .union live draft⟩
private def text : Domain := ⟨false, .string⟩
private def nullable : Domain := ⟨true, .string⟩
private def liveOnly : Domain := ⟨false, live⟩

-- Agreement means equal domains, regardless of the spelling order of an enum.
example : Spec status generated text := (checkSpec_iff _ _ _).mp (by rfl)

-- A permissive consumer cannot mask a changed fact or generated signature.
example : checkSpec liveOnly generated text = false := by rfl
example : checkSpec status liveOnly text = false := by rfl
example : checkSpec status text text = false := by rfl

-- The generated enum starts with "live", which the consumer accepts.
-- The other branch supplies the concrete counterexample.
example : checkSpec status generated liveOnly = false := by rfl
example : Rbs.failures generated.field liveOnly.field = [.scalarType] := by rfl
example : Rbs.Reason.scalarType.witness generated.field liveOnly.field = .string "draft" := by rfl

-- A nullable reader always has a present observation, including when it returns nil.
example : checkSpec nullable nullable nullable = true := by rfl
example : checkSpec nullable nullable text = false := by rfl
example : Rbs.failures nullable.field text.field = [.nilValue] := by rfl
example : ¬ Rbs.Accepts nullable.field .missing := by decide
example : Accepts nullable .nilValue ∧ ¬ Accepts text .nilValue := by
  exact ⟨rfl, by intro h; contradiction⟩

-- Static agreement leaves open which return was actually observed.
example : checkSpec status generated text = true := by rfl
example : rejections status generated text (.scalar (.string "draft")) = [] := by rfl
example : rejections status generated text .nilValue = [.facts, .generated, .parameter] := by rfl
example : rejections status generated text (.scalar (.string "other")) = [.facts, .generated] := by rfl

-- A passing observation cannot imply static compatibility.
example : rejections nullable nullable text (.scalar (.string "note")) = [] := by rfl
example : rejections nullable nullable text .nilValue = [.parameter] := by rfl
example : ∃ f g p v, rejections f g p v = [] ∧ checkSpec f g p = false :=
  ⟨nullable, nullable, text, .scalar (.string "note"), rfl, rfl⟩

private def unknown : Return := .scalar (.string "unmapped")
private def observed : List Return := [.scalar (.string "live"), .nilValue, .nilValue]
example : possible status generated text observed = false := by rfl
example : possible status generated nullable observed = true := by rfl
example : possible status generated text [unknown] = true := by rfl
example : possible nullable nullable text [.scalar (.string "hello")] = false := by rfl
example : Accepts (lowerBound status observed) .nilValue := by rfl
example : ¬ Accepts (lowerBound status observed) unknown := by
  rw [lowerBound_iff]
  simp [status, Accepts, Rbs.ScalarExpr.Accepts, draft, live, observed, unknown]
example (candidate : Return → Prop) (coversNil : candidate .nilValue) :
    ¬ Fits candidate text :=
  observation_blocks (f := status) (g := generated) (by decide) coversNil
example : ¬ ∃ candidate, Covers status observed candidate ∧ Fits candidate text := by
  rw [← possible_iff status generated]
  decide

-- A skipped call supplies no argument, including when nil is admissible.
example : guardedPossible status generated text observed = true := by rfl
example : guardedPossible nullable nullable text [.nilValue] = true := by rfl
example : guardedPossible status generated text [.scalar (.integer 0)] = false := by rfl
example : truthy (.scalar (.integer 0)) = true := by rfl
example : truthy (.scalar (.string "")) = true := by rfl

private def changing (n : Nat) : Return × Nat :=
  (if n = 0 then .scalar (.string "live") else .nilValue, n + 1)

example : captured changing 0 = (some (.scalar (.string "live")), 1) := by rfl
example : captured changing 1 = (none, 2) := by rfl
example : repeated changing 0 = (some .nilValue, 2) := by rfl
example : ¬ Accepts text (changing 1).1 := by intro h; contradiction
example : Accepts (lowerBound status observed) (changing 0).1 := by
  rw [lowerBound_iff]
  exact .inl (.inr rfl)
example : Accepts (lowerBound status observed) (changing 1).1 := by rfl

-- Even when both return values coincide, the state can expose a second read.
private def counting (n : Nat) : Return × Nat := (.scalar (.string "live"), n + 1)
example : (repeated counting 0).1 = (captured counting 0).1 := by rfl
example : repeated counting 0 ≠ captured counting 0 := by
  rw [ne_eq, repeated_iff]
  intro stable
  have state : (2 : Nat) = 1 := congrArg Prod.snd (stable rfl)
  contradiction
