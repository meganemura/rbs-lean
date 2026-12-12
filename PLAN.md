# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** A conditional call on a single captured status
value excludes all three observed nil arguments. It changes behavior
and requires the same value to be used twice. Re-reading a stateful
reader can supply nil or change state. The next question concerns
the origin of the unexpected return.

**Next action.** Model one successful write of a string to a string
enum followed by decoding. Compare the generated string-keyed overload
and its keyword control on the string fragment. Keep model assumptions
about persistence and enum decoding explicit.

**Claim and risk.** Under a decoder mapping known labels to themselves
and unknown labels to nil, check whether every admitted string results
in a value accepted by the reader. A wide writer and a non-nullable
reader may admit a concrete counterexample. A database constraint,
custom serializer or integer-backed enum may invalidate the assumed
transition. Do not infer actual storage behavior from RBS alone.

**Exit test.** Replay a failing string-keyed write and a valid control.
Handle an unknown label under a nullable reader, a missing known label
in the reader and a rejected keyword control. Check the supplied
writer signatures independently. Preserve the earlier reader checks.

**Then decide.** Use the observed discrepancies to choose whether to
test a tighter writer contract, additional persistence preconditions or
a broader enum model before adding more scalar constructors.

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
