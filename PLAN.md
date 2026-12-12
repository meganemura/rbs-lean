# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** At argument 1, reversing overlapping overloads
changed the result expected by Steep and Scarp. The union model and
RBS::Test admitted the same pairs in both orders. Each order permitted
a result that caused a missing method in a statically checked client.

**Next action.** Add an explicit first-matching policy for exact
values alongside the existing union policy. Reuse the same finite
partition and preserve all previous decisions by default. Distinguish
a literal argument from a variable statically typed Integer.

**Claim and risk.** For a given value, first-match results refine
the union of matching results. Reordering can break substitution
for that policy. A model over actual values cannot predict which
overload an expression of a broader static type selects.

**Exit test.** Prove both policies decidable with concrete witnesses.
Show that reversing the overlapping pair changes the literal verdict
in both directions and preserves the disjoint control. Check policy
agreement on the real Process declarations. Keep the typed-variable
observation as a limit on the inference claim.

**Then decide.** Look for a usable compatibility criterion for
order-sensitive edits, including detecting when all matching clauses
agree on their result domains. Avoid treating a runtime value as the
static type of an arbitrary expression.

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
