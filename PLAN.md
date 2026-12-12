# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The verdict now rejects contradictory aligned entries.
The JSON reader, however, discards earlier entries with the same key.
Swapping two declarations of x changed acceptance to rejection. The theorem
cannot recover evidence already lost by parsing. See the [input experiment](EXPERIMENTS.md).

**Do next.** Move duplicate detection ahead of normalization, including
escape-equivalent names. Return an input error for either order.
Defer String and nested records until this boundary is tested.

**Exit test.** Replay both orderings, an escaped key, a nested duplicate
and a valid request in the same stream. Keep all existing valid cases.
If this passes, prioritize a proof that the two input maps align by name.
If not, reconsider the wire representation before extending the type model.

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
