# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The checker now proves key alignment, row inclusion
and witness validity for two independent decoded maps. The next test
exposed a difference that the Integer-only model cannot express.
RBS::Test 4.2.0 accepts `{id: "s"}` against `{ ?id: Integer }`. It also
accepts an explicit nil. Check the value contract independently before
attributing these results to a parser or runtime checker.

**Next action.** Introduce String alongside Integer. Construct a value
from each source field to fill the rest of a counterexample. Prove the
single-field and map decisions and witnesses for both types. Retain the
default Integer input and replay the old corpus.

**Exit test.** Cross the two scalar types with required and nullable flags.
Check missing, explicit nil, integer and string values at each type against
the actual RBS parser and RBS::Test. Require a concrete one-key reproducer
for every new class of disagreement. Include a failing two-key substitution
whose non-failing key requires a String.

**Then decide.** If discrepancies survive the parser, separate runtime
value checks from static substitution and test each with the same witness.
If a witness fails its source, fix construction before adding other types.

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
