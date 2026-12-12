# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** With successful identity-mapped string writes,
a reader for every string-keyed input must admit every enum label
and nil. The shop demo replays the unknown-label witness in Rails.
The full static comparison and the live demo now have a CI job.

**Next action.** Compose the writer and decoder with an actual
consumer parameter. Test whether any intermediate reader contract
could accommodate all decoded writes and fit that parameter. Compare
this requirement with a conditional call on one captured return.

**Claim and risk.** Making a reader nullable may account for every
writer result while leaving the parameter incompatible. A rejected
decoded value rules out any intermediate contract passing it through
unchanged. Some writes fail or are never followed by the modeled call.
Checking the composition must not imply that this path is reachable.

**Exit test.** Distinguish the keyword and string-key overloads for
a String parameter. Change the reader and parameter independently.
Show a guarded call that excludes nil and an incompatible non-nil
label that the guard forwards. Reuse the same signatures, facts and
witness when replaying the full shop example.

**Then decide.** Investigate tighter writer declarations or storage
preconditions based on which edge fails. Keep the existing checks
independent so a signature change cannot mask an observed failure.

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
