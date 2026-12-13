# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Two `pick(:same)` calls are sites at byte
offsets 229 and 262. The first carries `String` and the
second carries `Symbol`. Tydy `extract-local` of the first
replaces that call with `saved` and inserts
`saved = pick(:same) # $ String` above `use`. The new
selector is at 226. The other selector moves from 262 to
280, and its four bytes stay `pick`. The old place 229 does
not transport, because it sits inside the removed span.
CRuby returns `"same"` and records `[:same, :used, :same]`
before the extract, after it, and when the two comments are
exchanged. Scarp types both calls as `::Tray#pick` returning
`::Symbol`, with one `::Symbol` argument and no diagnostics.
The checkout `f0960e1` and scarp 0.1.0 agree. The call JSON
does not carry the place or the explicit application.
[TypeArgumentPlace](Rbs/TypeArgumentPlace.lean) proves one
place repeated is not two sites (`duplicate_place`) and that
a pairing of only one selector drops the other
(`one_site_drops`, `one_selector`). The transported places
preserve the arguments (`places_preserved`). Exchanging the
arguments is a difference (`exchanged_arguments`).
`EditTransport.transport_preserves_bytes` keeps the retained
selector's bytes, and `transport_rejects_crossing` is why
229 does not move.

**Shared with tydy.** The extract keeps both selectors and
the comment that was written on each. One site named for
both is not the pairing. The Ruby result can stay the same
while the two type arguments are exchanged, and that
exchange is not the extract.

**Next action.** A selector whose spelling the edit changes
cannot be followed by its old bytes. Replay an extract that
replaces `pick` with a different selector. Reject a pairing
of the old place with the new spelling when the slice
differs, even if the type arguments match. The tuple
callback and the array length guard stay in their own
sections.

**Claim and risk.** The places are the offsets measured for
this file. The proof does not read them from Prism, and it
does not resolve the comment to a type Scarp selected. The
retained selector's bytes are unchanged, and the moved call's
text is the removed span copied back. A selector the edit
rewrites is outside the proof. Method redefinition and
asynchronous exceptions stay outside.

**Exit test.** Replay an extract that changes the selector
spelling. Record Scarp and CRuby, and the bytes at the old
place and the new one. Reject a pairing that keeps the type
arguments and the Ruby result while the selector slice
differs.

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
A selector the edit rewrites still needs a check that the bytes match.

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
