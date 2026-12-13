# Lean adoption plan

See the [research goals](docs/goals.md) for the long-term scope and the
[repository skill](.agents/skills/rbs-lean-verification/SKILL.md) for the iteration procedure.

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Tydy `769f555` refused to extract `offset()`
from `receiver()[offset()]` when the preceding receiver raises
`RuntimeError`, and wrote the extraction on the literal String
control `"tea"[offset()]`. Forcing the refused edit keeps a
clean Scarp check. Scarp types each indexing call as
`::String#[]` with argument `::Range[::Integer]` and result
`(::String | nil)`, the range clause
`(::range[::int?] range) -> ::String?` at line 1417 of the core
signature it loaded. The final exception stays `RuntimeError`
(`"missing receiver"`), while `offset()` runs first and the
CRuby trace changes from `[:receiver]` to
`[:offset, :receiver]`. [IndexException](Rbs/IndexException.lean)
proves in general that a pure, non-failing predecessor preserves
outcome, exception and trace (`pure_predecessor_preserves`),
that a failing predecessor skips the operand in the original
expression (`failing_predecessor_skips_operand`), and that a
different operand error changes the raised exception
(`failing_predecessor_changes_error`). On the concrete Tray
projection, Lean proves trace preservation for the literal
control and same-exception trace divergence for the failing
receiver for every initial trace, and rejects a forced replay
that retains `RuntimeError` while dropping `:offset`.

**Shared with tydy.** Matching the final exception class and
message is insufficient to validate an extraction. Keep ordered
observable effects separate from both static overload facts and
the final exception. Establishing `pure_predecessor_preserves`
requires showing that every expression preceding the extracted
operand is pure and cannot raise before the operand runs.

**Next action.** Test conditional skipping under safe navigation
(`&.`), followed by short-circuit operators (`&&` / `||`),
repeated block evaluation, and `next`. For `&.`: compare a
refused effectful argument against a pure literal or symbol
argument that Tydy allows to move ahead of the nil check, and
mechanically check the AST-to-purity premise that separates
them.

**Claim and risk.** The Lean proof establishes general
preservation only under the explicit premise that the
predecessor always succeeds without altering state
(`∀ state, pre state = (.ok value, state)`), and the concrete
replay projects the fixed `receiver` and `offset` helpers of
the Tray fixture. The link from Ruby AST syntax (such as Tydy's
`inert_tree?` check) to purity and non-raising behavior, as well
as the absence of method redefinition or asynchronous
exceptions, remains outside the proof. Next, mechanically check
the syntactic guard conditions that justify moving an operand
past a conditional boundary such as `&.`.

**Exit test.** Replay a safe-navigation extraction with both
`nil` and non-`nil` receivers, comparing actual Tydy refusal on
an effectful argument and acceptance on a pure symbol argument,
plus a forced counterexample. Record Scarp and CRuby
results and event traces, prove conditional skipping and
pure-argument preservation in Lean, and reject a fabricated
replay that omits an argument side effect executed on `nil`.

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
