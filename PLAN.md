# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The composition check can rule out any intermediate
reader contract for a decoded write and a parameter. Widening just the
reader leaves this result unchanged. A guard excludes nil and still
passes an incompatible non-nil label through to the call.

**Next action.** Generalize the check from one input parameter to
substitution of unary method contracts. Preserve argument and return
correlations across overloads. Treat overlapping alternatives as a
union of permitted results for that input and document this choice.

**Claim and risk.** Every argument accepted by the required method
must be accepted by its replacement. For each such argument every
modeled result of the replacement must be permitted by the required
method for that argument. Flattening inputs and outputs independently
can hide swapped results. Ordered overload resolution, exceptions,
mutation and identity are separate questions.

**Exit test.** Reuse the finite literal partition to prove a complete
decision over arbitrary integers, strings and nil. Return a missing
argument or a distinguishing argument and result. Test swapped returns,
overlap, variance, nullable inputs, malformed declarations and a real
unary signature. Keep the earlier evidence and shop demo reproducible.

**Then decide.** Compare how concrete checkers resolve overlapping
alternatives before claiming the model describes RBS overload semantics.
Postpone new enum forms until the contract boundary is clearer.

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
