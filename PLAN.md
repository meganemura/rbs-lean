# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Inclusion of literal types, scalar bases and unions
is now decidable with proved witnesses. Steep agreed on 196 ordered
pairs and RBS::Test confirmed all 125 counterexamples. The known record
disagreements still supply a useful negative control.

**Next action.** Run Scarp 0.1.0 on the very same files and signatures
as Steep. Preserve distinctions between checker disagreement, shared
divergence from the model and an adapter failure.

**Exit test.** Require the negative control on each run. Compare every
generated record and scalar verdict, then replay the reduced arithmetic
example. A skipped file must fail the comparison.

**Then decide.** Investigate any new divergence first. Otherwise bring
the scalar witness construction into record fields and check that a
failure at one key can coexist with literal restrictions elsewhere.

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
