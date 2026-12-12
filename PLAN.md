# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Inclusion and emptiness are decidable for scalar
intersections. Distinguishing an empty source from a source with one
possible value gave a small, runnable precision example. The next
opportunity to test the existing record proof is a recovered Rails
attribute type whose nullability matters to a caller.

**Next action.** Compare a saved attribute read domain with the generated
zero-argument reader, then check inclusion in the type expected by a
consumer. Make the scope explicit. A check of two artifacts cannot
establish that every Ruby object obeys the facts at runtime.

**Exit test.** Use real generated signatures. Check a finite enum,
a nullable string and an incompatible consumer. Preserve nil as a
value. Reject ambiguous readers and untyped evidence. Test altered
facts and signatures independently.

**Then decide.** If these checks work, connect the expected type to an
actual method signature and measure uncovered attributes. Revisit
intersections inside records when the input requires them.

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
