# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Tydy `inline-local` refuses to move `key()`
into `items.map`, because the read is inside the block and the
value runs code. It writes `item.fetch(:tea)` when `saved = :tea`
is read once in the next statement, which cannot repeat.
One element records `[:key]` whether `key()` is inside the
block or before it, and both return `["cup"]`. Two elements
return `["cup", "cup"]` either way, but the inside form records
`[:key, :key]` and the outside form records `[:key]`. A symbol
records no events for one element or two.
[BlockRepeat](Rbs/BlockRepeat.lean) proves the repeated trace
has one event per run (`repeated_length`, `two_events`), that
one run agrees with computing `key()` once (`one_agrees`), and
that two runs do not (`two_differs`) even though the values
agree (`two_values`). A pure value computed once has an empty
trace for every count (`pure_preserves`). Scarp types `map` as
`::Array#map`, the block clause
`[T] () { (E item) -> T } -> ::Array[T]` at line 1288, and
each `fetch` as `::Hash#fetch` returning `::String`, the
single-key clause at line 1180, with no diagnostics. The
replay rejects two cups that keep only one `:key`.

**Shared with tydy.** An effectful read inside a block must
stay computed once if that is what the source does. Inlining
it would repeat the effect. A pure symbol may be copied into
the block, and it may also be inlined when the read is not in
a block. Matching the array of cups is not enough: the number
of `:key` events is separate evidence. `extract-local` of
`key()` on its own line inside the block writes the assignment
there, so the effect still repeats.

**Next action.** Replay an iteration that uses `next` to skip
the rest of a block. Compare an effectful expression after
`next`, which must not run on that iteration, with a pure
expression Tydy can move when `next` cannot skip it.

**Claim and risk.** `repeated_length` counts events produced
by the body itself. It does not derive that count from a
Prism block or from how many times a method yields. The pure
trace is this symbol helper, not a proof about every inert
syntax. Method redefinition and asynchronous exceptions stay
outside the proof. An empty receiver is not in the replay.

**Exit test.** Replay a block with `next` before an effectful
call and before a pure expression. Record Scarp and CRuby for
an iteration that hits `next` and one that does not. Prove the
skipped iteration does not run the trailing effect, and that a
pure trailing expression does not add an event when it does
run. Reject a replay that keeps the result and adds the
skipped event.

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
