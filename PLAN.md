# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** `ChildOfPrependedParent.const_get(:MARKER)`
returns `:mixin`, and `const_source_location` reports
`ParentWithPrepend`'s line. `IncludeSelfOverBase` selects
`Mixin` for both. CRuby 3.4.8.
[ConstantLocation](Rbs/ConstantLocation.lean) gives
`const_get` the prepended modules before each superclass
and `const_source_location` the class before its own
prepends (`ancestor_prepend_diverges`,
`receiver_include_agrees`). With no prepend on an
ancestor the two orders agree
(`no_ancestor_prepends_orders_agree`).

**Shared with tydy.** The same split is `ConstantOrder`
there. The prepend refusal names both owners. Receiver-only
`include` stays refused and names `Mixin` for both. The
inheritance-chain decision stays as it is.

**What the extractor does.** On that prepend layout,
`extract-local` writes nothing. The blocker names both
owners: `const_get selects Mixin, const_source_location
selects Parent`. Receiver-only `include` writes nothing
and names `Mixin` for both. Scarp checkout `f0960e1`
checked the calls.

**Decision.** Receiver-only `include` stays refused.
`receiver_include_agrees` says both lookups select
`Mixin`. The supported fragment does not check that
included declaration's line. The blocker names `Mixin`
for both. A dynamic `include` keeps the plain refusal.

**Claim and risk.** The orders are the ones written in
`constGetOrder` and `sourceLocationOrder`. The proof does
not read `ancestors` from Ruby. It does not cover an
include on the ancestor, a reopening, or `autoload`.
Method redefinition and asynchronous exceptions stay
outside.

**Next action.** None for this decision.

**Exit test.** Done. The refusal names `Mixin` for both
lookups and writes nothing.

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
