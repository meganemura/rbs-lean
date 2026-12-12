# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** In a nested call we can now recover both inputs
independently. Receiver positions locate the producer and sink in RBS.
Six predictions matched Steep and Scarp. The four actual local edits
matched the predicted writes and rollbacks. Reordering the parameters
and renaming the receivers preserved the prediction. A receiver copied
to a local is currently rejected.

**Next action.** Track the origin of a receiver through a straight-line
sequence of local copies. Prove that looking up its original parameter
recovers the same value as executing those assignments for any initial
arguments. Try the same representation for arguments to a tuple writer.

**Claim and risk.** A copied reference keeps its old value when the
source variable is rebound. Following the last assignment to each name
can choose the wrong consumer. Equal parameter types can hide this error.
Treat unknown expressions and unresolved reads as unsupported.

**Exit test.** Distinguish copying before and after rebinding with two
possible sink parameters. Check origins against CRuby object identity
even when types coincide. In the distinct-type cases check downstream
requirements and diagnostics separately. Keep all direct-call controls.

**Then decide.** Use the origin only for values that reach the call.
Mutation of the object and effects of intervening calls need their own
model before generalizing beyond local copies.

## Parallel experiment on mutable tuples

[The fixed-length checker](TUPLES.md) separates reading snapshots from
writing through an alias. Nine of 21 accepted calls in a 144-case corpus
allow an update that invalidates the source type. The direct assignment checker now
uses the actual position and right-hand parameter type. Two methods
differing only in the slot can have opposite results. The forwarding
checker uses the enclosing method's parameters and optionally one
preceding store. Computing the exact reachable shape allowed a call
previously rejected on entry types alone. Checking the original shape
after both stores caught a second-slot violation. Next connect local
copies of either argument to their actual parameter origins and verify
that a reassigned array cannot silently retain its old contract.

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
