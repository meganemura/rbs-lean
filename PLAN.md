# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Recovered facts and generated signatures agreed for
19 of 39 shop attributes in the supported fragment. The Lean proof
justifies checking their values against an actual method parameter.
A Rails enum reader nevertheless returned nil for a persisted,
reloaded non-null column containing an out-of-enum value.

**Next action.** Check explicit observations against all three existing
domains. Keep each result separate from the static verdict. Record the
observed value, its identifier and its input digest. Leave the declared
domains unchanged when the observed value contradicts them.

**Claim and risk.** Prove the observation verdict for any modeled
return, including nil. If the static comparison succeeds and the facts
admit the observation, so do the generated reader and the consumer.
A missing observation can be confused with nil, or a handful of valid
samples can be misreported as evidence of universal coverage.

**Exit test.** Show an accepted enum value and the observed nil for the
same compatible status signature. Also check nullable note, a wrong
literal, integers, wrong selectors, duplicate IDs, missing values and
unsupported JSON types. Maintain all earlier checks and CLI contracts.

**Then decide.** Revisit the reliability of recovered domains using
observed failures before adding nominal classes or intersections inside
records. Keep runtime collection outside the proof.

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
