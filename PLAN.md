# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** A single recorded replacement in the installed
`RBS::Buffer#lines` now identifies the matching `map` selector by
transporting its original byte interval. Reformatting the block
preserved the explicit String when the comment stayed on the opening
line and detached it when it moved to the closing line. Both
checkers' default diagnostics and CRuby's results agreed across the
edits. A multibyte insertion before the call shifted its offset and
introduced a second `map`, which Lean rejected as a proposed match.
The experiment left an overwritten selector outside the comparison.

**Shared with tydy.** An unchanged source interval can connect
a call across a concrete edit. Confirm the call in each parsed
version and compare the resolved argument pair, including absence.
When a selector is changed by the edit, this mapping cannot
establish correspondence.

**Next action.** Check factory argument masking under an explicit
outer type application and a trailing type assertion. Extend the
observed model with the condition that permits an otherwise
suppressed inner comment. Include both `Data.define` and
`Struct.new`, and check block bodies independently.

**Claim and risk.** The edit theorem proves byte preservation
for a span wholly inside an unchanged part. The experiment couples
that span to a matching parser selector and reads the checker's
argument trace. A matching token alone can occur under a changed
lexical context, and the preserved type vector is one check on a
source edit.

**Exit test.** Replay the same inner comment when the factory has
no outer annotation, when its opening line carries a type application,
and when its end line carries a type assertion. Classify both the
outer call and every affected interior call. Record actual type
arguments when Steep reaches a method instantiation and keep cases
with incomplete trace evidence explicit. Revisit the condition
from the factory masking proof with the resulting controls.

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
