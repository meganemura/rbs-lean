# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The first matching result always lies in the
union. The reverse holds exactly when every consumer accepting the
first is safe for all matching results. Replaying the two failed
Choice checks reproduced the predicted missing methods. A variable
typed Integer can select a different alternative from literal 1.

**Next action.** Select the first clause admitting the entire supplied
static argument type. Record the selected clause or absence of a match.
Check its result against the consumer expected at the call site.
Compare a literal with the same value bound to a broader local.

**Claim and risk.** Prove selection and the consumer check for a supplied
expression type. Singleton arguments should agree with exact-value
selection. Extracting or inlining a local can change the supplied type
without changing the value. Inferring the type of a Ruby expression
or the safety of the edit is a separate problem.

**Exit test.** Reproduce literal 1, variable Integer and a disjoint
control with no broad match. For the Choice edits compare constrained
String and Integer clients with the broader union client. Keep the
actual static checker and local-edit results independent of Lean input.

**Then decide.** Investigate how to obtain the argument and consumer
types from the real checker without assuming the desired outcome.
Preserve explicit limits for expressions requiring type inference,
overload heuristics or contextual typing.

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
