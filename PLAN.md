# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** All 63 two-key Steep disagreements reduce to six
one-key programs. CRuby distinguishes two arithmetic failures from
four observations of key presence. The [experiment log](EXPERIMENTS.md)
and [stand-alone example](test/steep) keep the results reproducible.

**Next action.** Protect the full path from Lean to Ruby. Automate
the proof audit, example checks and CLI corpus. Keep pinned external
observations identifiable separately from failures of the formal model.

**Exit test.** A changed diagnostic or a missing negative control must
fail the relevant check with a useful explanation. A proof hole must
fail the audit. Test the checks locally before running them in CI.

**Then decide.** With this baseline, use the same scalar observations
to compare union and literal types. Prioritize a failing real RBS example
if evidence points to a larger gap in the current fragment.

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
