# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The unary method checker preserves input and
output correlations. Real RBS 4.3.0 overloads for three Process
methods extend their 4.2.0 contracts in this model. Flattening their
inputs and outputs independently admits a wrong result for 0.

**Next action.** Compare the union-of-matching-results policy with
actual static calls and runtime contract checks when alternatives
overlap. Use a literal input plus a broad input, swap declaration
order and include a disjoint control.

**Claim and risk.** The union model is order-independent for each
input. A checker may prefer one overload based on argument precision
or declaration order. A runtime contract check may accept any
matching pair. Reordering declarations could affect clients even
when both contract inclusions hold.

**Exit test.** Inspect both declaration orders at the same arguments.
Check the result at consumers with different parameter types.
Verify any claimed counterexample through a safe instance method.
Keep actual Process methods strictly declaration-only.

**Then decide.** Add an explicit ordered policy if an observed
difference can be explained by a precise alternative semantics.
Avoid generalizing to arbitrary Ruby dispatch from one implementation.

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
