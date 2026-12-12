# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**Do first.** Move the well-formedness assumption on aligned fields into
the executable check. The current proof needs one type pair per key, yet
the input adapter supplies the list. Adding more types now would spread
that assumption. Keep the JSON format stable.

**Exit test.** Prove a successful validation supplies the exact premise for
the multi-key theorem. Prove that the guarded verdict implies inclusion or
a genuine counterexample without asking callers for a uniqueness proof.
Run the original corpus, and challenge the boundary with contradictory
entries for a single key at the Lean level.

**Decision after the test.** If normalization can discard a conflict before
Lean sees it, prioritize the input boundary over adding scalar types.
Otherwise replace the zero filler by a source inhabitant and try String.
Record the observation and update this section before starting either.

## Route to a usable checker

1. Validate input. Account for key alignment, duplicate fields and unsupported
   shapes. A parser error must never count as evidence against subtyping.
2. Extend value types. For each new constructor, define membership and build
   a witness first. Require both directions of the decision theorem and a
   replayable counterexample before composing types.
3. Exercise real signatures. Translate a small RBS corpus, replay witnesses
   with Ruby, and compare independent checkers on identical inputs. Separate
   a disputed semantic choice from a bug in an adapter or a checker.
4. Protect proved behavior. Check the proofs and a small deterministic
   corpus in CI. Add generated cases and shrinking when exhaustive testing
   ceases to fit. Keep every minimized counterexample as a regression.

## Working agreement

At the start of a work session read the current decision. Take one item,
write the claim, likely failure and exit test before coding. After running
it, update the decision with the evidence, the next action and what moved
down the list. If an assumption fails, repair or narrow the claim before
adding scope. Record changes to the plan in Git. Keep detailed results in
[the experiment log](EXPERIMENTS.md).
