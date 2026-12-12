# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** We can now recover receiver positions after local
copies and reassignments. The execution theorem works for arbitrary
initial values. Four sink checks agreed with Steep and Scarp. Two
receivers with the same type remained distinguishable by CRuby identity.
The tuple adapter uses the same local-copy model.

**Next action.** Compare an original and a proposed edit on the same
parameters. Check that both pass the same references to the final
calls, including the receivers. Keep the selected result check separate.

**Claim and risk.** In the copy fragment, the origin lists must agree
for these reads to have equal values under all initial assignments.
Overlapping argument types or testing with a shared object can hide a
different receiver. Unresolved reads cannot justify preservation.

**Exit test.** Check a safe inline and an inline across a rebinding,
including a case with the same static types. Compare the proposed
programs in CRuby and check whether the editing tool writes or rejects
the change. Test a distinguishing initial assignment and a case where
two initial arguments coincide.

**Then decide.** Extend to argument passing beyond positional locals
only after fixing the call structure and evaluation order under test.
Defer general effects and object mutation in this comparison.

### Decision after the receiver comparison

**What changed.** A changed reference is observable on distinct
arguments even when both calls typecheck. The editor wrote the
direct inline and refused all three cases with a reassignment.
One refusal had equal receiver origins. See the twenty-seventh review.

**Next action.** Check the binding of one positional argument and
one named keyword in a method with optional parameters. Relate Ruby
call syntax to actual RBS parameter slots.

**Claim and risk.** The same value reaching a different slot can
trigger a different default. Equal types or testing only with the
default value can hide the change. Omission must remain distinct
from an explicit value. Exclude splats and arbitrary defaults.

**Exit test.** Compare a keyword shorthand, an explicit keyword
and a positional call against a fixed signature. Verify the slot
and omission evidence independently with CRuby. Include one case
where both static checks pass and the delivered argument differs.

**Then decide.** Align observations with the editing experiment.
Defer multiple keywords, splats and default expressions with effects.

## Parallel experiment on mutable tuples

[The fixed-length checker](TUPLES.md) separates reading snapshots from
writing through an alias. Nine of 21 accepted calls in a 144-case corpus
allow an update that invalidates the source type. The direct assignment checker now
uses the actual position and right-hand parameter type. Two methods
differing only in the slot can have opposite results. The forwarding
checker uses the enclosing method's parameters and optionally one
preceding store. Computing the exact reachable shape allowed a call
previously rejected on entry types alone. Checking the original shape
after both stores caught a second-slot violation. Local copy tracking now links
the caller's arguments to the writer's actual store, even across
reassignments. Replaying a case with a stale name exposed a further
gap. A preserved array can coexist with a later read of the wrong
object. The optional final read now checks the origin and the exact
observed element domain. CRuby confirmed that preserving a broad
tuple can still leave a failing method call. Following a separate
consumer parameter now distinguishes two destinations for the same
write, confirmed by CRuby and RBS::Test. Comparing symbolic element
origins now catches edits that pass both contracts but change the
recipient, the array or the delivered argument. It accepted a real
inline-local edit. Repeating a write exposed a remaining limitation.
An optional trace now distinguishes both duplicate and reordered
stores despite matching final states. Next check an early exit or
exception before the second write. The current model assumes both
stores complete and cannot infer which events precede a failure.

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
