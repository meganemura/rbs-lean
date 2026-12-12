# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The lifted CRLF view now restores four
comments in one Buffer client. Three explicit type comments
supply four method reads, including the two sibling calls
that share one comment. The fourth comment asserts the result
expression's array type. Dropping one of the restored method
applications kept the diagnostics and expression assertion
while changing the arguments read at its call.

**Shared with tydy.** Identify matched calls by their roles or
an independently validated source interval. Multiple calls
can share a comment and its coordinates. Keep the ordered
argument reads, value-expression assertions and diagnostics
as separate observations on those identities.

**Next action.** Compare a refactoring with a moved expression
assertion. Reuse the call and coordinate checks and identify
the original expression, the extracted value and the read at
the edited call. Include a case where the call contract and
diagnostics agree while the inferred value expression type
changes.

**Claim and risk.** The lifted view in this example rebuilds
only the listed method applications and type assertion. The
projected source has no other annotation mappings. The
individual call roles and the operand of the assertion have
independent fixture evidence. The replay checks these observed
keys, ordered arguments and value types.

**Exit test.** Reproduce a value expression and a local read
that differ in where the assertion applies. Report the old and
new operand type with the same call under both versions. Add
a counterexample to comparing only return type and diagnostics,
and reject a stale expression pairing in Lean.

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
requires a complete shared call-site inventory. Otherwise a client could
submit the same omissions for two different programs. The wire replay
checks reordered rows, changed argument vectors, duplicate identities and
missing observations. A client still needs independent evidence that its
inventory covers the relevant calls and that the two site identities
correspond. Test this next on tydy's extract and inline round trip.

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
