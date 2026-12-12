# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Static edits can be checked against all previous
consumer types. In both directions the Choice edit loses a possible
consumer. A client declared to return the union still accepts each
edit. Specific requirements for these clients are supplied by hand.

**Next action.** Identify an explicit downstream method parameter
from RBS for a small nested call. Keep this separate from the universal
edit check. Obtain the inner argument independently of overload selection
as in the isolated expression experiment.

**Claim and risk.** A resolved downstream parameter can distinguish
a particular client that remains compatible from one that breaks.
Inferring a receiver or a parameter by consulting the resulting
diagnostic would make the prediction circular. Require an unambiguous
declared receiver and a unique ordinary parameter in the fixture.

**Exit test.** Compare a String parameter, an Integer parameter and a
union parameter across the two edit directions. Reject unresolved,
overloaded or untyped consumers. Verify the actual predictions against
independent typed calls. Preserve the earlier overload-order controls.

**Then decide.** Consider more expression forms only when the origin
of the supplied argument and consumer types can be recorded separately.
Keep runtime effects and mutable objects outside this static claim.

## Parallel experiment on mutable tuples

[The fixed-length checker](TUPLES.md) separates reading snapshots from
writing through an alias. Nine of 21 accepted calls in a 144-case corpus
allow an update that invalidates the source type. The direct assignment checker now
uses the actual position and right-hand parameter type. Two methods
differing only in the slot can have opposite results. The forwarding
checker now uses the enclosing method's parameters when the call is
the first statement. It distinguishes a narrow actual argument from
the wider writer parameter. A preceding mutation remains unsupported.
Check whether earlier statements preserve the two inputs before
extending the analysis beyond method entry.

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
