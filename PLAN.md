# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Tydy refuses to extract `key()` from
`item&.fetch(key())` and writes `saved = :tea` before
`item&.fetch(saved)`. Forcing the refused edit on a nil
receiver still returns nil, and CRuby records `[:key]` instead
of `[]`. A present hash returns `"cup"` with `[:key]` on both
sides. The symbol returns `"cup"` or nil with no events, before
and after the write. Scarp types every `fetch` as
`::Hash#fetch` with result `(::String | nil)` and no
diagnostics. That call is the single-key clause
`(::Hash::_Key key) -> V` at line 1180 of the core it loaded.
[SafeSkip](Rbs/SafeSkip.lean) proves a pure argument is quiet
on nil (`symbol_is_quiet`) and that hoisting it preserves the
result and trace (`symbol_preserves`, from `eager_iff`). A nil
receiver skips an effectful argument (`absent_skips`) and the
hoist runs it (`forced_absent`, `absent_events_differ`). The
same effectful argument is preserved when the receiver is
present (`present_effect_preserves`). The replay rejects a
forced observation that keeps nil and drops `:key`.

**Shared with tydy.** A symbol argument may move ahead of `&.`
because it does not run code. An effectful argument must stay
inside the guard. Matching a nil result is not enough: the
argument's events on that path are separate evidence. Scarp's
selected method stayed `::Hash#fetch`. The printed argument
type of the symbol literal is `::Hash::_Key` and becomes
`::Symbol` once the symbol is a local.

**Next action.** Replay an extraction across `&&` and `||`.
Compare a refused effectful operand with a pure operand Tydy
allows to move, on both the short-circuit path and the path
that evaluates it. Then repeated block evaluation, then `next`.

**Claim and risk.** `symbol_preserves` uses the premise that
the argument returns one value and the same state, which
`symbol_is_quiet` shows for this symbol helper. It does not
derive that premise from `safe_symbol_argument?` or
`inert_tree?`. Method redefinition and asynchronous exceptions
stay outside the proof. The concrete helpers are the Tray
`key` and the symbol `:tea`.

**Exit test.** Replay a `&&` or `||` extraction with an
effectful operand Tydy refuses and a pure operand it writes.
Record Scarp and CRuby on both the short-circuit value and the
value that evaluates the operand. Prove that a false left side
of `&&` skips the right, that hoisting the right runs it, and
that a pure right side is preserved. Reject a replay that keeps
the short-circuit result and drops the hoisted side effect.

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
