# Fixed tuples and writes through aliases

## Question and plan

Can a caller pass `[Integer]` to a parameter of type `[Integer | String]`?
Test the exact-length interpretation used by RBS::Test. First compare
snapshots. Then let the recipient overwrite an existing slot. Check
whether every allowed write preserves the original binding's type.
Require a decision theorem for each case and replay negative results on
real Ruby arrays.

## Run the example

From the repository root, with the pinned observation bundle installed:

```sh
lake build
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/tuples.rb read '[Integer]' '[Integer | String]'
bundle exec ruby script/tuples.rb shared '[Integer]' '[Integer | String]'
```

The first check succeeds. The second exits 1 with this witness.

```json
{"before":[0],"index":0,"value":""}
```

An unsupported type exits 2. The adapter accepts fixed tuples of
integer and string types, including literals, unions and nullable
elements. The empty tuple has one value, the empty array. A nil slot
and an absent slot differ. Nested tuples and nil-only elements are
currently unsupported.

For JSON Lines use `.lake/build/bin/rbs-check --tuple`. Each element uses
the same required field, nullability and type data as a reader domain.
Send one object per line. The following request reproduces the example.

```json
{"id":"cart","access":"shared","source":[{"type":"Integer","required":true,"nullable":false}],"target":[{"type":["Integer","String"],"required":true,"nullable":false}]}
```

A read failure includes a complete source tuple that the parameter
rejects. A write failure includes a starting tuple accepted by both
types and a zero-based replacement. The Ruby adapter reports runtime
membership separately, before and after that write.

## What the proof covers

[Tuple.lean](Rbs/Tuple.lean) uses [reader values](Rbs/Reader.lean).
`check_iff` characterizes acceptance. In read mode every source
tuple must also satisfy the target. In shared mode every in-bounds
assignment allowed by the target must preserve the source.
`writes_iff` proves the write condition, including the length check,
equivalent to reverse inclusion. It relies on every admitted element
type having an inhabitant. `read_failure` and `write_failure` prove
the emitted examples. `change_valid` proves a stronger property.
The reported update breaks the source type for any valid starting tuple.

A shared check considers an ordinary mutable array of fixed length.
It does not cover resizing, an overridden indexing method, frozen
arrays or mutation of objects inside slots. Read mode makes no promise
that a particular recipient refrains from writing. The parser and
mapping from RBS to the model are outside the Lean proof.

## Review

`ruby test/tuple_cli.rb` checked 24,642 requests against an independent
enumeration and rejected eight malformed requests. The observation
bundle runs `bundle exec ruby script/compare_tuples.rb`. On 144 calls,
Steep 2.1.0 and Scarp 0.1.0 agreed with reading snapshots. They rejected
123 calls. Of the 21 accepted calls, nine allowed a write that changed
the source type. Each witness was replayed using RBS::Test membership.
The same experiment reads the installed core declarations for
`Integer#gcdlcm` and `String#partition` and replays the inferred writes
on their actual return values. These methods return valid arrays. The
later mutation through a wider alias breaks the original contract.

In [the Ruby fixture](test/tuple/cart.rb) both checkers accept the
[declarations](test/tuple/cart.rbs) and client code. The witness for
`Cart#total` enters with `[0]`. The method `change` writes an empty
string into slot 0. The original caller then sends `bit_length` to
that string and raises `NoMethodError`. With the RBS::Test hook active
the reported error is instead an argument type error for the already
mutated array. The test checks the original exception as its cause.

This is evidence of a difference between snapshot compatibility and
preserving aliases across writes. It does not establish that RBS mandates
a particular mutability policy. The next useful distinction is whether
a given method can actually write the dangerous slot. A reader that only
observes the tuple should retain the wider domain when justified.

## Follow-up on a direct write

When the body consists solely of `amount[0] = text`, a blanket permission
to write every slot overstates the effect. Run the following under the
observation bundle.

```sh
bundle exec ruby script/tuple_store.rb 'Cart#change' test/tuple/cart.rb test/tuple/cart.rbs '[Integer]'
```

The final argument is the caller's supplied tuple type. Prism extracts the
slot and both parameter references. RBS supplies the array and value domains.
The adapter checks the initial read, the assignment against the declared
slot and the assignment against the caller's slot, in that order. A failed
check exits 1 and reports `read`, `declared_write` or `caller_write`.
The example reports `caller_write` with an empty string. A preserved
contract exits 0. Unsupported bodies exit 2. No project code is loaded.

The proof of `store_iff` reduces preservation for every initial array and
every allowed right-hand value to reading one singleton tuple as another.
The adapter assumes the selected method runs with arguments satisfying
their declarations and ordinary Array behavior. It requires a directly
declared two-parameter void method and one assignment at a nonnegative
literal index. It does not prove dispatch or infer the caller's type.

With the same two-slot parameter contract and a caller holding
`[Integer, String]`, writing a String at 0 broke the caller's type.
Writing at 1 preserved it. CRuby confirmed both outcomes. Ten unsupported
bodies, including dynamic indices and an additional clear, were rejected.
Next investigate how to derive the original tuple from a concrete call
without assuming an unverified return annotation.

## Follow-up on a forwarding call

The caller mode obtains both argument types from a direct call and its
enclosing method declaration. Run it from the observation bundle.

```sh
bundle exec ruby script/tuple_store.rb --caller 'Cart#total' test/tuple/cart.rb test/tuple/cart.rbs
```

The first statement must invoke another instance method in the same
class on implicit self, passing the two parameters once each in either
order. No previous statement can change their bindings. The checker
identifies the assignment method, source line and argument domains.
It checks the read, the value argument against its parameter, and the
actual forwarded domain against each view of the written slot.
A value argument mismatch reports `value_argument` before examining
the effect of a store.

`Tuple.forward_iff` proves these checks necessary and sufficient for
admitting both inputs and preserving both array contracts immediately
after the assignment. It assumes the declared caller inputs, method
resolution and standard array semantics. It does not certify subsequent
statements or control flow. The closed example reproduces the failing
lookup on the witnessed empty string. Restricting the forwarded input
to Integer preserved the slot even with a broader writer parameter.
Seven unsupported calls were rejected, including a prior mutation.
A useful next step is to model updates preceding the call and determine
whether their effects invalidate the entry contracts.

## Refining an array before forwarding

Caller mode now permits one preceding assignment using the same array
and value parameters, for example

```ruby
def total(amount, text)
  amount[0] = text
  change(amount, text)
  amount[0].bit_length
end
```

With input `([Integer | String], Integer)`, the first assignment makes
the argument fit a narrower `[Integer]` parameter even when its old
element was a string. The same call without that assignment fails the
universal read check. With `([Integer], String)` the first assignment
itself violates the original contract and produces `prior_write`.
A read witness in this mode describes the array **at the call**.
The result includes `prior_index` and the callee's `index`.

`Tuple.image_iff` characterizes all reachable arrays by replacing
exactly one slot domain. `Tuple.prepare_iff` proves the five checks
equivalent to both argument obligations and preservation of the caller
contract after each write and the callee contract after its write.
The second write uses the same scalar, even if the two indices differ.
The CRuby tests cover successful narrowing and failure at a distinct
second slot. An intervening clear, unknown value, swapped store or
out-of-bounds assignment is unsupported. Standard unfrozen Array
operations and the declared incoming domains are still assumptions.

## Following an array through local copies

Both methods can now copy and reassign locals. For example, the caller
may save the array, reuse the original name for the scalar, and forward
the saved reference. The writer can do the same before its store.

```ruby
def total(amount, text)
  saved = amount
  amount = text
  change(saved, amount)
  saved[0].bit_length
end

def change(amount, text)
  target = amount
  amount = text
  target[0] = amount
end
```

The report's zero-based `positions` name the two caller parameters
that supply the array and scalar, in writer order. The checker resolves
the optional prior store at its own statement and compares its origins
with the call's. The writer must still write its second argument into
its first. Given this checked condition, `Origins.relay_iff` proves
that the reported positions are exactly the ones whose values reach
the store for every choice of argument values, including references.
This proof concerns copying references. The tuple theorems separately
describe mutation of the referenced object.

The tests replayed the empty-string failure through a saved reference,
and a successful write in both parameter orders. Six unsupported
variants include copying via `dup`, conditional rebinding and updating
a different object. The final read remains outside the verdict. In
particular, reading `amount` instead of `saved` can now read a scalar
even when the array contract survives.

## Checking the next read

Use the observation bundle to include a final call to Integer#bit_length.

```sh
bundle exec ruby script/tuple_store.rb --bit-length 'Cart#total' test/tuple/cart.rb test/tuple/cart.rbs
```

The original example still fails at `caller_write`. Widening the
caller's tuple to `[Integer | String]` admits the write but now reports
`receiver` with the empty string. This witness is an element at the
reported `read_index`. The normal `--caller` check stops after the write.

The extra mode checks that a final local refers to the forwarded array
after any intervening local copies, then checks an in-bounds literal
read against Integer. A different origin or unmodeled statement gives
`unsupported`. For writes of one scalar, `Tuple.observation_iff` proves
the read check equivalent to all possible observed elements satisfying
the consumer domain. A slot touched by either write has the forwarded
domain. Other slots retain their original domains. The proof assumes
the modeled writes take place. The adapter checks the earlier contract
obligations separately. It relies on Ruby extraction and the usual
Integer method contract and does not prove the method implementation,
its return value, or the absence of unrelated exceptions.

CRuby reproduced the failure on an untouched second slot. Writing the
integer to that slot before forwarding made the same call return 4.
Seven unsupported tails included a stale variable, a dynamic index and
an intervening clear.

## Resolving the downstream RBS parameter

```sh
bundle exec ruby script/tuple_store.rb --consumer 'Basket#publish' test/tuple/consume.rb test/tuple/consume.rbs
```

This mode accepts three or more required positional parameters. A final
`saved.accept(later[0])` takes its receiver from a separate parameter
with an absolute, top-level class type. The method must have a single
positional parameter and one signature. Both local origins are resolved
after the write. The report records the receiver's parameter position,
method and RBS parameter span alongside the array and value positions.
It reuses `Origins.positions_iff` and `Tuple.observation_iff` with the
extracted parameter domain. Ruby parsing, RBS lookup and dispatch are
assumptions. The consumer body and the caller's return are outside the
claim.

The fixture saves a Text object before rebinding its local to a Count.
Sending the updated element to Text is permitted. Changing only
`saved.accept` to `text.accept` reports `consumer` with a witness of
`""`. Under the same write, CRuby raised NoMethodError on the string
and RBS::Test caught an argument mismatch at Count#accept. Eight
unsupported cases included a stale array reference, safe navigation
and overloads. Two recipients accepting the same type may still have
different effects. A successful result alone cannot justify swapping
them.

## Comparing the array and delivered element across edits

The JSONL mode `--tuple-edit` compares two sequences of in-bounds
writes of the same forwarded value followed by one indexed read.
Here is a change that leaves the array identical and delivers a
different element.

```json
{"id":"read","source":[{"type":"Integer","required":true,"nullable":false},{"type":"Integer","required":true,"nullable":false}],"before":{"writes":[0],"read":0},"after":{"writes":[0],"read":1}}
```

The source fixes the length n. Initial elements have tags 0 through
n-1, and the forwarded value has tag n. In this example the final
array is [2,1] on both sides, and the delivered tags are 2 and 1.
`Tuple.tags_iff` proves that comparing these symbolic results decides
equality for arbitrary initial elements and a common forwarded value.
The proof follows by mapping the tags to actual values. It includes
inputs where tags represent equal values. A mismatch distinguishes
origins, which may coincide for particular RBS literals. This mode
alone does not check RBS membership or the consumer's identity.
It models final state and the argument, excluding intermediate reads,
write counts, interception and exceptions.

The independent Ruby comparison tested all 1,444 pairs with one or
two writes and widths one through three against every binary input.
Five malformed cases were rejected. The remaining step is to pair
this comparison with the source-level origin and contract checks.

## Checking a proposed inline

```sh
bundle exec ruby script/tuple_edit.rb 'Basket#publish' test/tuple/consume.rb test/tuple/inlined.rb test/tuple/consume.rbs
```

The two source files share a signature. The adapter first runs the
consumer check on each file. It requires the same writer, the same
parameter positions for the array and forwarded value, and matching
recipient position and selector. It then runs the symbolic comparison.
The report includes both individual verdicts and input digests.
Exit 0 means preservation within this scope, 1 indicates a failed
obligation, and 2 indicates an unsupported shape. A change in origins
may be unobservable on restricted inputs. The checker does not claim
a concrete runtime failure for every refusal.

In the integration test the two consumer parameters have the same
class and accept both element types. Tydy actually removes the local
binding and the checker reads the written file. In a separate two-slot
test with identical slot types, CRuby matched five predictions. Moving
a read, moving a write and switching recipients each changed the
observation. Eliminating an alias and repeating the same write both
preserved it. The latter illustrates the limit of the comparison.
It excludes intermediate observations, overwritten local bindings
outside the method, custom accessors and exceptions. It does not
check other callers or verify the implementation of the recipient.

## Observing each write

Pass `--trace` before the selector to require equal ordered write
events as well. The result includes `same_writes` when the comparison
runs. If only the event sequence differs, the outer status is
`writes` even though the inner final-state check passes.
`Tuple.trace_iff` proves the combined criterion for all inputs of
the given width. The write event records index and forwarded value.
CRuby tests observed actual `[]=` calls with a forwarding singleton
method. They distinguished repeated and reordered stores, and matched
the successful inline. The trace assumes each store completes with
standard Array behavior. It omits reads, call boundaries and exceptions.

## Comparing effects on the path to an exception

```sh
bundle exec ruby script/tuple_edit.rb --guard 'Basket#publish' test/tuple/guard.rb test/tuple/late_guard.rb test/tuple/guard.rbs
```

Both writers contain exactly one indexed store and the statement
`raise ::ArgumentError if value.nil?` using the second parameter.
The caller may also store the value once before the call. The adapter
resolves the forwarded value's nullability from RBS. An early guard
excludes nil from the writer's store. A late guard must admit nil at
that slot if the caller can supply it. Both paths exclude nil from
the forwarded value when the final consumer is reached.

The example returns `exception_prefix` (exit 1). Starting with
`["a", "b"]` and passing nil, CRuby raised ArgumentError in both
versions without calling the consumer. The first left `["a", nil]`
after writing index 1. The second left `[nil, nil]` after writing
indices 1 and 0. A non-nil input delivered the same value on both
sides. Restricting the caller to String made the difference unreachable.

In JSONL mode, add a Boolean `nullable` to a `--tuple-edit` request
and a `prior` array to each side. Each array must be a prefix of that
side's writes and lists just the stores completed before raising.
`Tuple.guardFailure_iff` proves the verdict equivalent to equality
of the ordered events, resulting array, and exception or delivery
for all inputs of the same width and allowed nullability.
`Tuple.guarded_store_iff` justifies the early store's narrowed domain.
The model quantifies over arbitrary non-nil values, so an origin
difference need not be visible for a particular literal constraint.

The model assumes ordinary Array operations, nil? and Kernel#raise,
a fixed ArgumentError, and no handlers. It excludes backtraces,
messages, other exception sources, and effects of the recipient.
The adapter checks one precise guard spelling and rejects other forms.
The Ruby comparison exercises 1,152 pairs including unreachable
exception paths. The replay loads only its own RBS fixture to avoid
combining different versions of Basket and Text.

## Observing restoration during unwinding

```sh
bundle exec ruby script/tuple_edit.rb --ensure 'Basket#publish' test/tuple/ensure.rb test/tuple/late_ensure.rb test/tuple/guard.rbs
```

The caller saves one in-bounds element in a fresh local and wraps the
guarded call and consumer in an explicit begin/ensure. The only cleanup
writes the saved element back to the same slot. The adapter checks the
forwarded array's origin, both indices and the saved local, and rejects
reassignment of either binding, rescue clauses and other cleanup code.

`Tuple.unwind_iff` checks the guarded execution together with equality
of the cleanup indices. It includes the pending delivery or exception,
the writes and array at entry to ensure, the restoration event and the
array afterwards. `restored_slot` proves that the original element is
restored on both paths. `restore_contract` proves that restoration
preserves the caller contract if the original and pending arrays
satisfy it. A different cleanup slot reports `restore_slot` even if
the rest of the comparison succeeds.

The example still reports `exception_prefix` on nil. Both versions
raised ArgumentError and left the array as `["a", nil]`. CRuby recorded
writes at [1,0] versus [1,0,0]. The final array alone hid the extra
mutation. On a successful call the consumer saw the temporary value
before cleanup. Renaming the saved local preserved the observations.
Eight unsupported variants were rejected.

The delivery model above stops at the consumer boundary. The following
extension describes when its result also justifies the behavior across
the callback. Both models assume cleanup succeeds.

## A shared callback can return or raise

`Tuple.same_consumer` extends the successful comparison in
`--ensure` mode to an arbitrary **common** callback. It receives the
same array state, element and external state in both runs. It can
change the array through an existing reference, record side effects,
return a result or raise. `bypass_consumer` proves that the guard
failure skips the callback. `consumer_raised` proves that restoration
preserves the pending consumer exception and the external state left
by the callback, and restores the saved element if still in bounds.

Twelve CRuby executions exercised the original writer, a local rename
and the late guard. The callback changed both elements before either
returning or raising a particular RuntimeError object. The first slot
was restored, the other retained the callback's change, and the raised
object kept its identity. Neither nil path invoked the callback.

The tool checks receiver position and selector. It does not establish
that two implementations of the callback coincide. The theorem assumes
the same behavior given the same modeled inputs, including any relevant
external state. Ruby applications must also keep the restoration index
in bounds and the array writable. A callback can still violate an RBS
contract. Equal effects do not imply those effects are safe. Arbitrary
rescue clauses remain outside the current check.

## If the callback freezes the array

`Tuple.same_cleanup` adds a possible FrozenError during the attempted
restoration. It uses the same callback and the same predicate on its
external state to determine whether the array is frozen on both sides.
`Tuple.frozen_exit` proves that a rejected restoration retains the array
left by the callback. It replaces a pending return with FrozenError.
If the callback was already raising, that error becomes the cause.
The theorem concerns the kind and cause of the exception. It does
not compare error messages, backtraces or newly allocated identities.

Six CRuby runs checked the frozen receiver, both slots, and the
presence and identity of the cause. They start outside any enclosing
rescue, with an initially writable array. The checker does not infer
whether a callback freezes the array. The proof covers either answer
when callback behavior and the freeze predicate are shared. It does
not cover different callbacks, resizing below the saved index or other
failures during restoration.

## The callback is its own method

`Marker#call` is extracted from the publish body. It is run
on `["c", "c"]` before `Basket#publish` calls it. Both the
returning run and the run that raises a supplied
`RuntimeError` leave `["temporary", "persistent"]`. The
argument string is not read. `publish` with `"c"` restores
slot 0 and leaves `["a", "persistent"]`, and the raised
object is the one supplied to `Marker`. A nil value raises
`ArgumentError` without calling `Marker`, and the array is
`["a", nil]`.

Scarp reports no diagnostics on the method. Both `[]=`
calls return `::String`, and `raise` returns `bot`. The
checkout `f0960e1` and scarp 0.1.0 agree.

[CallbackBody](Rbs/CallbackBody.lean) turns that record
into the consumer. `returning_cleanup` and
`raised_cleanup` are the two exits after restoration.
`nil_skips` is the guard failure. `argument_unused` is the
ignored element. `callback_sees_both_writes` is the array
at the call. `raised_is_not_returned` rejects using the
returning exit for the raising body.

The body in this check always writes both slots. The proof
does not read an arbitrary method. A callback that freezes
the array is a separate observation.

## A freezing callback is observed first

`Marker#call` freezes its array and otherwise leaves the
elements in place. On `["c", "c"]` the array stays
`["c", "c"]` and `frozen?` is true. With no failure the
method returns `:returned`. With a supplied `RuntimeError`
it raises that object, and the array is still frozen.

`Basket#publish` calls that method after writing `"c"`
into both slots. Restoration then raises `FrozenError`.
The array stays `["c", "c"]`. The cause is nil when the
body returned, and the supplied `RuntimeError` when the
body raised.

Scarp reports no diagnostics. `freeze` returns
`::Array[::String]` and `raise` returns `bot`. The
checkout `f0960e1` and scarp 0.1.0 agree.

[FrozenCallback](Rbs/FrozenCallback.lean) uses that
record as the freeze predicate. `frozen_keeps` and
`frozen_keeps_the_error` are the two exits, with the
array unchanged. `frozen_cleanup` and `raised_and_frozen`
are those exits after the writes that precede the call.
`seen_before_the_body` is that array, `["c", "c"]`.
`writable_restores` is the same array when it is not
frozen: slot 0 becomes `"a"`. `frozen_is_not_restored`
rejects treating the frozen observation as that
restoration.

The body does not write its slots. The proof does not
read an arbitrary method. Resizing below the saved index
stays outside.

```sh
lake build Rbs.FrozenCallback
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
bundle exec ruby script/frozen_callback.rb /tmp/frozen-callback.lean
bundle exec ruby test/method/frozen_callback.rb
```

```sh
lake build Rbs.CallbackBody
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
bundle exec ruby script/callback_body.rb /tmp/callback-body.lean
bundle exec ruby test/method/callback_body.rb
```
