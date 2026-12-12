# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**Why the order changed.** Adding String was the next type-system goal.
Checking aligned entries exposed a lost-input problem first. Reversing
contradictory JSON fields reversed the verdict. Both orders now give input
errors, including escaped duplicates. The scanner is tested, but it is
outside the proof. The [experiment log](EXPERIMENTS.md) records both steps.

**Next action.** Prove the alignment step. Start with two separately
decoded key-to-type maps. Define their meanings independently. Construct
the aligned field list in Lean and prove that the list covers each key
exactly once with the correct source and target types. Route the checker
through that function. Leave raw JSON decoding outside the claim.

**Exit test.** Show that substitution on the original maps is equivalent to
the aligned decision for equal domains. A reversed order must give the same
answer. Removing a key or changing one side's spelling must give an input
error. Replay the current 274 valid and 20 invalid requests.

**Then decide.** If the proof and replay agree, add String with a typed
witness constructor. If a map drops evidence, reduce the failure to a
two-key example and change the adapter first. Avoid a second independent
parser unless a test shows the existing boundary cannot be enforced.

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
