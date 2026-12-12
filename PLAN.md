# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Integer and String records have proved substitution
and typed witnesses. A direct comparison found eight differences between
Lean and RBS::Test across 32 values. Six concern present optional fields.
The one-key Steep differences all concern missing fields. Keep the two
questions separate. See the [experiment log](EXPERIMENTS.md).

**Next action.** Reduce Steep disagreements to reproducible programs.
Delete matching fields on both sides, retaining a candidate only when
the checker pair still disagrees in the same direction. Replay the
result with real Ruby and RBS files. Preserve cases where a read fails
and distinguish them from cases where only presence is observable.

**Exit test.** Each of the 63 two-key differences should reduce to a
one-key pair that still disagrees. Require a real Steep run and an
independent Ruby observation for the reduced programs. Do not count
a parser error or an unchecked file as a successful reduction.

**Then decide.** If any pair is irreducible, investigate key interaction
first. Otherwise protect the reduced corpus and decide how to extend
membership beyond two scalar types.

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
