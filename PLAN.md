# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Tydy refuses to extract `key()` or `:tea`
from the right operand of `flag && item.fetch(...)` and of
`flag || item.fetch(...)`. It writes `saved = :tea` before
`item.fetch(saved)` when that fetch is not under either
operator. Forcing the effectful hoist keeps the short-circuit
result and records `[:key]`: false `&&` returns false, and
true `||` returns true. The path that evaluates the operand
returns `"cup"` with `[:key]` either way. Forcing the pure
hoist keeps both results and records no events.
[ShortCircuit](Rbs/ShortCircuit.lean) proves a false left side
of `&&` skips the right (`and_false_skips`) and that hoisting
an effectful right runs it (`and_false_hoisted`,
`and_false_differs`). A true left side of `||` does the same
(`or_true_skips`, `or_true_hoisted`, `or_true_differs`). The
evaluating path preserves the effect (`and_true_effect`,
`or_false_effect`). A pure right operand is preserved for both
operators and both flags (`pure_preserves`). Scarp types every
`fetch` as `::Hash#fetch` returning `::String`, the single-key
clause `(::Hash::_Key key) -> V` at line 1180, with no
diagnostics. The replay rejects a false `&&` that keeps false
and drops `:key`.

**Shared with tydy.** A pure symbol under `&&` or `||` is
refused even though hoisting it preserves the result and the
trace. The same symbol is written when the fetch always runs.
Matching the short-circuit result is not enough: the right
operand's events on that path are separate evidence. The
printed argument type of `:tea` is `::Hash::_Key` and becomes
`::Symbol` once the symbol is a local.

**Next action.** Replay an extraction around a block that can
run more than once. Compare an effectful body Tydy refuses to
move with a pure operand it writes when the read cannot repeat.
Then `next`.

**Claim and risk.** `pure_preserves` is the concrete symbol
helper, which appends nothing. It is not derived from the
syntax of a symbol or from `inert_tree?`. The model treats the
left flag as an already computed boolean, so it does not
include a side effect of the left operand. Method redefinition
and asynchronous exceptions stay outside the proof.

**Exit test.** Replay a block extraction with an effectful
body Tydy refuses and a pure operand it writes. Record Scarp
and CRuby for one run and for two runs of the block. Prove
that repeating the block repeats an effectful body and does
not repeat a pure value that was computed once. Reject a
replay that keeps both results and drops one of the repeated
events.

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
