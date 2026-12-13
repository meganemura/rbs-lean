# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Tydy `extract-local` of `key()` after
`next` writes `saved = key()` still after `next`, so a
skipped iteration still does not run it. `inline-local`
refuses `saved = key()` when `next` sits between the
assignment and the read. It writes `item.fetch(:tea)` when
`saved = :tea` is the next statement and `next` cannot skip
that read. A nil element returns `[""]` and records nothing
when `key()` is after `next`. The same element records
`[:key]` when `key()` is before `next`, and the result stays
`[""]`. A present hash returns `["cup"]` with `[:key]` either
way. A symbol after `next` returns `[""]` or `["cup"]` and
records nothing. The single `item.fetch(:tea)` returns
`"cup"` and records nothing, before and after the inline.
[NextSkip](Rbs/NextSkip.lean) proves the skipped iteration
has an empty trace (`skip_quiet`), the completed iteration
records `:key` (`run_effect`), and the hoist keeps the empty
result while adding that event (`skip_hoist`,
`skip_differs`). The completed iteration agrees either way
(`run_same`). A symbol has an empty trace on both iterations
(`pure_preserves`). Scarp types `map` as `::Array#map`, the
block clause `[T] () { (E item) -> T } -> ::Array[T]` at
line 1288, and each `fetch` as `::Hash#fetch` returning
`::String`, the single-key clause at line 1180, with no
diagnostics. `key()` is `::Tray#key` returning `::Symbol`.
The checkout `f0960e1` and scarp 0.1.0 agree. The replay
rejects a skipped `[""]` that adds `:key`.

**Shared with tydy.** An effect after `next` must stay after
`next`. Moving it before `next` keeps the skip result and
adds the event. A pure symbol may move when `next` is not
between the assignment and the read. Matching `[""]` is not
enough: the skipped event is separate evidence.

**Next action.** The JSON Lines entry for explicit type
arguments still needs a shared call-site inventory. Test that
inventory on tydy's extract and inline round trip. The same
omissions must not be accepted for two different programs, and
the two site identities have to correspond. The tuple callback
and the array length guard stay in their own sections.

**Claim and risk.** `skip_quiet` is this iteration's sample,
not a derivation from a Prism `NextNode`. An `ensure` after
`next` still runs, and this proof has none. `pure_preserves`
is this symbol helper, not every inert syntax. Method
redefinition and asynchronous exceptions stay outside the
proof.

**Exit test.** Replay one extract and one inline that name
call sites. Reject an inventory that pairs those sites while
dropping a call one side still makes, or that reuses one
site's omissions for the other program.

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
