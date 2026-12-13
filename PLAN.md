# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** `Marker#call` freezes the array it
receives. Run on `["c", "c"]`, the array stays
`["c", "c"]` and is frozen. With no failure the method
returns `:returned`. With a supplied `RuntimeError` it
raises that object. `Basket#publish` then raises
`FrozenError` and leaves `["c", "c"]`. The cause is nil
when the body returned, and the same `RuntimeError` when
the body raised. Scarp reports no diagnostics. `freeze`
returns `::Array[::String]` and `raise` returns `bot`.
The checkout `f0960e1` and scarp 0.1.0 agree.
[FrozenCallback](Rbs/FrozenCallback.lean) keeps that array
(`frozen_keeps`, `frozen_keeps_the_error`,
`frozen_cleanup`, `raised_and_frozen`). The array the
body sees is the one the two writes produced
(`seen_before_the_body`). A writable array is restored
(`writable_restores`, `open_array_restores`). Treating
the frozen observation as a restoration is rejected
(`frozen_is_not_restored`).

**Shared with tydy.** This record is the freezing
callback. It is not a tydy edit, and the
constant-location decision stays as it is.

**Next action.** None in these decisions. The callback
body, the length guard, and the freezing callback are
recorded. Resizing below the saved index, and a callback
different from the one observed, stay outside the proofs.
The diagnostic-place chain stays closed.

**Claim and risk.** The body freezes the array it is
given and does not write its slots. The proof uses that
record. It does not infer an arbitrary Ruby body. Method
redefinition and asynchronous exceptions stay outside.

**Exit test.** Done for these decisions. A second run of
the same freezing body repeats this measurement.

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
stores despite matching final states. Moving a nil guard changed
the writes completed before ArgumentError while preserving normal
execution. The checker now compares those paths when nil is reachable.
A caller restoring a slot in ensure produced identical final arrays
despite different write histories. We now check the pending state and
restoration event as well. A common consumer can now mutate shared
state and raise. A frozen array made cleanup replace a pending
exception and retain the original as its cause. The proof now covers
this outcome under a shared callback and freeze predicate. Next link
the abstract callback to a small extracted Ruby body. Check its
behavior independently before relying on the shared-callback premise.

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

The JSON Lines entry point for explicit type argument comparison
takes the calls each program makes and the links between those
identities. A client cannot submit one program's omissions for another,
or pair some of the calls while dropping one a program still makes.
The extract and inline round trip is the replay. Two calls that share
a method name are identified by the symbol they receive. Two calls
that also share that symbol are identified by the selector's place.
A selector the edit rewrites has to keep its bytes. The comment
text is not the return type Scarp reports. That argument type
is the role, not the comment. On this signature `T` is absent
from both, so a comment exchange leaves the printed types
alone. When the return is `T`, the comment changes the
printed return. The mismatch message names the body and the
declaration, not that printed return. Its range is the method name in `def pick`,
not the call. A blank line above that definition moves
the line by one and leaves the printed return. A blank
line after the definition and before the call leaves the
diagnostic line and moves the call.

## Working agreement

At the start of a work session read the current decision. Take one item,
write the claim, likely failure and exit test before coding. After running
it, update the decision with the evidence, the next action and what moved
down the list. If an assumption fails, repair or narrow the claim before
adding scope. Record changes to the plan in Git. Keep detailed results in
[the experiment log](EXPERIMENTS.md).

## Parallel experiment on homogeneous arrays

[Array element preservation](ARRAYS.md) now covers arbitrary finite
lengths. Comparing append and indexed assignment exposed a nil gap
even when both aliases have exactly the same element type. Both static
checkers accepted the reproducer. Next infer the minimum length needed
at a specific store and check whether a preceding length guard provides
it. A universal counterexample using an empty array can be unreachable
in a particular method.
