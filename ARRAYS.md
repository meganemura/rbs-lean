# Homogeneous arrays

Can a method taking Array[B] use a caller's Array[A] and preserve
the caller's element type? Compare reading, appending, and writing at
a fixed nonnegative index. From the observation bundle run

```sh
bundle exec ruby script/generic_array.rb read 'Array[Integer]' 'Array[Integer | String]'
bundle exec ruby script/generic_array.rb append 'Array[Integer]' 'Array[Integer | String]'
bundle exec ruby script/generic_array.rb assign 'Array[Integer]' 'Array[Integer]' 1
```

The first succeeds. The second can append a string. The third can
insert nil even though both element types are Integer. Starting from
an empty array, `xs[1] = 1` produces `[nil, 1]`. The
[regression case](test/array/gap.rb) raises NoMethodError on
`xs.fetch(0).bit_length`. Both pinned static checkers accepted it.
RBS::Test detected the mutated argument with that exception as cause.

[GenericArray.witness_none_iff](Rbs/GenericArray.lean) proves the
decision equivalent to accepting every source snapshot and preserving
its contract for every modeled write the target permits. A failed
read has a singleton witness. Every unsafe write is exposed on an
empty array. For assignments, [store_iff](Rbs/GenericArray.lean)
isolates the nil obligation precisely when the index exceeds the length.
The model assumes ordinary successful Array writes, arbitrary finite
lengths and unbounded natural indices. It excludes overridden methods,
frozen receivers, allocation failures and negative offsets.

The JSONL mode `--array` takes an id, source and target element domains
as in the tuple checker, and an access string. Only assign takes an
index. Exit codes for the Ruby command are 0 for preservation, 1 for
a witness and 2 for unsupported syntax.

RBS 4.2.0 declares Array with unchecked covariant elements. The read
prediction matched Steep and Scarp on 64 pairs, 25 of which passed.
Of those 25, 17 admitted a harmful append. At index 1 the same 17
admitted a harmful value and five more admitted harmful padding.
These are differences between checking a call and guaranteeing the
postcondition of an alias. The experiment does not attribute them to
an implementation bug. The eight types are a selected corpus, not an
estimate of production risk.

## A length guard before the write

`Scores#update_if_nonempty` returns early when `xs.length < 1`.
At `xs[1] = 1`, the remaining arrays therefore have length at least one
if nothing changes the array between the guard and the store. Both
the append and overwrite cases preserve `Array[Integer]`.

`GenericArray.guardedStoreSafe_iff` connects the executable predicate to
preservation for every initial array at or above the given minimum and
every admissible written value. If the minimum is below the index, an
array of exactly the minimum length makes the nil obligation necessary.
Either way, the written value must still fit the source element type.
The Lean predicate takes the minimum as input. The Ruby adapter
extracts it from a literal early return such as `return 0 if xs.length < 1`.

```sh
bundle exec ruby script/guarded_array.rb 'Scores#update_if_nonempty' test/array/gap.rb test/array/sig/gap.rbs
bundle exec ruby script/guarded_array.rb 'Scores#clear_alias_and_update' test/array/gap.rb test/array/sig/gap.rbs
```

The first command proves preservation of the array's elements at the
selected store under the model. The second rejects it. The adapter
follows direct assignments of aliases before the store and resets the
minimum to zero for `clear` on any of them. Any other statement before
the store returns an unsupported result. The analysis assumes the
ordinary meanings of `length`, `<`, `clear` and `[]=`. It stops at
the first indexed store and covers only that store's element invariant.

`Scores#clear_and_update` adds `xs.clear` between the guard and the store.
Its nonempty input `[2]` becomes `[nil, 1]`, and the next read raises
`NoMethodError`. Clearing through an alias produces the same result.
Steep and Scarp accept both methods. Next test where this matters in
array-heavy project code before adding support for more call patterns.

A first scan for literal positive indexed assignments found two useful
cases in the pinned dependencies. The scan covered literal offsets only.

RBS 4.2.0 creates a two-element tuple before writing index one in
`lib/rbs/ast/ruby/comment_block.rb`. The observation test extracts
that length and index from the installed gem and sends them to the
`overwrite` operation. `GenericArray.isOverwrite_iff` proves that
the decision characterizes writes that match ordinary list replacement
for any element type, including an opaque object such as a Prism
comment. CRuby retained both tuple slots for comments with and without
a space after the marker. The checker rejects changed indices two and
three. This verifies the length and write shape, under the assumption
that the prefix test cannot mutate the fresh tuple.

Steep 2.1.0 writes index one of a copy of a send node's children in
`lib/steep/type_construction.rb`. Steep's own parser supplied a child
array with a receiver and selector in four attribute and indexed
assignments using `||=` and `&&=`. The oracle confirms that each
selector write is in bounds. A safe-navigation assignment gave
`:csend`, outside the analyzed `:send` branch. This checks actual
parser output. The pinned Prism 2.1.0 visitors call Parser 3.3.14.0's
`call_method` or `index`. The first builds children as receiver,
selector, then arguments. The second gives the same layout with
`:[]` when `emit_index` is disabled, as in Steep's builder.
`op_assign` leaves either send's children intact. The
`GenericArray.store_selector` theorem verifies the replacement for
any receiver, selector and argument list with that layout.

The observation test also enables `emit_index` in a separate builder
and gets an `:indexasgn` whose second child is an index expression.
A manually constructed `:send` with only one child fails the overwrite
check. The constructor layout is therefore the premise to carry
forward when analyzing nodes built by later AST passes. A TracePoint in
the actual checker observes the setter calls passed to recursive
synthesis for `self.level ||= 7` and `values[0] ||= 7`. Both carry over
the original receiver and index arguments and append the right-hand
side. In CRuby, `receiver()[index()] ||= rhs()` calls each expression
once when the slot contains nil. A Ruby source expansion into a read
followed by a conditional setter calls the receiver and index twice.
The observation test reproduces this difference with identical return
values and array contents. A future comparison of Steep's AST paths
should distinguish type synthesis from the evaluation trace a
source-level rewrite needs to preserve.

## Saving the receiver and index

The [indexed-assignment model](Rbs/IndexedOrAssign.lean) proves that a
Ruby-style expansion using two fresh locals preserves the result and
final state for arbitrary modeled operations, including operations that
raise after changing state.

```ruby
target = receiver()
slot = index()
target[slot] || (target[slot] = rhs())
```

The CRuby replay compares both forms for initial values of nil, false and
zero, with and without an exception at each evaluation step. It records
the result or exception, array contents and evaluation order. The proof
assumes the new locals do not affect the operations or introduce an
observable change to scope. It models a single evaluated index and
does not observe reflection over the method's locals.

The Ruby adapter recognizes a method whose entire body is an indexed
`||=` with three explicit, zero-argument `.call` operands on locals.
Each operand must appear at the corresponding evaluation point in the
new body. The two temporary names must be distinct and absent in the
original, and the surrounding file must be byte-identical. The
verification command regenerates the proof from both snapshots and
checks it with Lean. Neither snapshot is executed by the adapter.

```sh
bundle exec ruby script/indexed_assignment.rb issue 'Slot#update' before.rb after.rb > IndexedProof.lean
bundle exec ruby script/indexed_assignment.rb verify 'Slot#update' before.rb after.rb IndexedProof.lean
```

The observation gate checks both commands, rejects a repeated index
evaluation and verifies that changing either a snapshot or the supplied
proof invalidates a previously issued proof. The Lean theorem allows
arbitrary key types.

`verify` lists the checks it performed and the assumptions it could
not check. The three library cases require the pinned gem version and
SHA-256 of the original source. Every case checks the unchanged
operands and surrounding context, fresh local names and regeneration
of the Lean proof. Reflection over the new locals and inspection of
source locations remain outside the model. The runtime test includes
a callback that reads its caller's line and can distinguish the two
forms.

A scan of the pinned libraries found 30 indexed `||=` nodes in 109
RBS files and 32 in 142 Steep files. The RBS ancestor graph uses
`(parents[child] ||= Set[]) << parent`, combining a Hash key, an implicit
receiver call and a use of the result.

An initial CRuby experiment used the installed RBS method and variants
loaded into subclasses. With two registrations sharing one child, the
version that saves the Hash and key left both edge maps and the calls
to `parents` and `children` unchanged. The version that repeats the
receiver expression produced the same maps but called `parents` an
extra time.

For this site the adapter accepts the installed RBS 4.2.0 source and an
edit that replaces only the indexed assignment with a `begin` expression.
`IndexedOrAssign.continued_preserves` proves that the following append
receives the same result and state, or is skipped on the same
exception. The observation suite replays the proof and rejects changes
to the append argument, the key, or the placement of the receiver
evaluation. The proof still excludes observation of the extra locals.

The adapter also recognizes the installed Steep 2.1.0
`Steep::AST::Types::Factory#method_type` cache. It requires the entire
constructor expression, including its nested calls and block, to
remain byte-identical. The test obtains the same converted method
type from the original and the rewrite and confirms that a second
lookup returns the cached object in both.

A test subclass rebinds the cache during the constructor expression.
The original and the saved-address rewrite write to the old Hash.
Moving the receiver read after the calculation writes to the new Hash.
The verifier rejects that edit. This experiment injects the rebinding
in a subclass to test the rewrite's behavior under callbacks.

The Prism scan found no indexed `&&=` or other indexed operator
assignments in the pinned RBS and Steep library sources. It did find
11 places where the result of indexed `||=` is assigned to a local.
RBS's `TypeNameResolver#try_cache`, called by `resolve`, assigns the
initialization result to `inner` and uses that same Hash to look up the
type name. The adapter verifies an expansion inside the assignment to
`inner`, with the subsequent `fetch` and its block unchanged.
The CRuby replay checks two contexts and a cached nil result.
Duplicating the inner Hash, changing the fetch key or changing the
context used to select the Hash is rejected.

## An argument across a nil guard

The [safe-navigation model](Rbs/SafeNavigation.lean) uses the same
result-and-state semantics as indexed assignment. Operations in both
models terminate normally or raise a modeled exception. If a rewrite keeps
receiver evaluation first but moves argument evaluation across the
nil guard, `SafeNavigation.eager_iff` gives the exact condition for
preservation in this model. Whenever the receiver returns nil, the
argument must return normally with no change in observable state.

For `receiver&.include?(probe())`, a raising `probe` is skipped on nil.
Moving it before the guard changes a nil result into an exception.
Even an argument that returns normally can change the trace. A false
receiver still runs the argument, which is why the model distinguishes
false from nil. A rewrite that also moves the argument before receiver
evaluation needs a separate ordering check.

In the pinned library sources, one RBS call and three Steep calls had
a method call in an argument to `&.`. For a real-site comparison,
RBS's `self_type_methods&.fetch(original.old_name, nil)` is now checked
by `script/safe_navigation.rb`. The supported edit gives the argument a
fresh local within a `begin` expression that stays inside the call's
first argument. It leaves the rest of the pinned definition builder
source byte-identical. Lean proves that the guard still determines
whether to run the argument. CRuby tests a successful alias routed
through a module self type and a missing alias.

Moving the expression outside the call is rejected. Any such extraction
needs either a proof that the receiver cannot be nil or evidence that
running the argument on the nil path cannot be observed. The same
adapter verifies a fresh local inside Steep's
`completion_handler&.call(handlers.values)`. The CRuby test traces
actual responses with and without a callback. An eager rewrite adds one
`Hash#values` call when the callback is absent, even though the method
still returns the same Boolean. The test instruments the Hash so the
extra call can be observed.

The RBS verifier also accepts extracting the second argument,
the literal `nil`, before the entire alias lookup statement. This
does not require proving that `self_type_methods` is non-nil.
`SafeNavigation.literal_default_preserves` proves that precomputing a
fixed value leaves the result and state unchanged, including when
the receiver or first argument raises. The adapter checks that only
the literal moved and that the new local is fresh. It rejects moving
`original.old_name` out of the guard and rejects changing the fallback
from nil to false.

The pinned RBS and Steep library sources use symbol, integer, nil,
false and string literals as arguments to safe-navigation calls.
The scan found no array or Hash literals in those positions. The
adapter also verifies extracting the immutable symbol from RBS's
`decl.decl.location&.aref(:type_params)` before the validator call.
CRuby passes through the same location for a parsed type alias and
passes nil when the source location is absent. The adapter rejects
replacing the symbol with a string or a different symbol.

The verifier also accepts the pinned RBS 4.3.0 validator snapshot used
by tydy. In that case the source digest establishes the original bytes.
It does not load RBS 4.3.0 into the verifier's RBS 4.2.0 bundle. A
`tydy extract-local` edit at `validate.rb:299` was issued and rerun
through the independent Lean verifier.

The adapter verifies extracting the key from
`entry&.fetch("source", nil)` in RBS's lockfile generator. It checks
the pinned source, the unchanged `frozen_string_literal: true` pragma,
and Prism's frozen flag for the plain literal. The CRuby control
observes the same frozen object across calls to the original and
edited methods. Disabling the pragma gives distinct mutable objects
and is rejected by the verifier. The result reports CRuby's
frozen-literal identity as a runtime premise.

With a mutable copy, `entry&.fetch(+"source", nil)` allocates only
when the receiver is present. CRuby's trace saw one additional
copy after the expression was moved early, while both return values
were unchanged. `SafeNavigation.allocation_eager_iff` proves the
corresponding condition when allocation is part of the state being
compared. For an operation whose successful evaluation increases
an allocation counter, moving it before the nil check preserves
result and state exactly if the receiver cannot be nil.

A scan of the pinned safe-navigation sites found only frozen string
literal arguments. The mutable copy is a replay control, so the
adapter still only accepts the pinned frozen source.

`SafeNavigation.sharing_changes_identity` gives a separate
counterexample that does not require observing the allocation
counter. Two successful fresh allocations produce distinct identity
tokens. A caller receiving both objects can distinguish them from a
rewrite that shares one object. The CRuby test keeps both versions
inside the nil guard. Both return nil for an absent receiver, but a
present receiver using `equal?` can distinguish the pair.

The actual tydy command was also tested on
`key = "source"; receiver&.same_key(key, key)`, where `same_key`
calls `equal?`. With frozen literals, `inline-local` wrote both
substitutions and the program kept its nil and true results. With
mutable literals, the same command refused to create a different
string at each read. The identity witness therefore explains an
existing product check.

The frozen edit now has an independent proof from the before and after
snapshots. The adapter requires one assignment of a plain frozen string
and a guarded call whose two arguments read that local. It verifies that
the receiver and selector are unchanged and both inlined literals have
the same spelling as the original. The proof relies on CRuby's interned
frozen literal identity and the absence of reflective access to the
removed local.

```sh
bundle exec ruby script/safe_navigation.rb issue-sharing 'Sample#compare' before.rb after.rb > SharingProof.lean
bundle exec ruby script/safe_navigation.rb verify-sharing 'Sample#compare' before.rb after.rb SharingProof.lean
```

The same commands accept a method whose only subsequent statement is
`receivers.map { |entry| entry&.same_key(key, key) }`. Prism must show
that both reads in the original block refer to the local in the
enclosing method. The `map` receiver and block parameter list must
remain unchanged. `SafeNavigation.literal_block_preserves` proves
that code observing the block only through calls receives the same
result and state for any sequence of invocations. It does not cover
reflection over the closure.

The verifier replayed the before and after files from an actual tydy
`inline-local` run. The CRuby control covers no calls, a nil receiver
and two calls on present receivers. In the present cases all observed
arguments stay identical by `equal?`. The matcher rejects block-local
shadowing and changes to the surrounding `map`.

The reflection control uses an Array subclass whose `map` reads the
block's binding. It returns `[true]` when the block can see the original
`key` local and `[false]` after inlining. An `Array` signature by
itself does not establish the proof's premise about how `map` uses
the block.

For a direct helper in the same class, the adapter can now check that
its entire body consists of `yield` calls on required positional
parameters. It refuses a helper that takes a block parameter, calls
another method, or evaluates an expression as a yield argument.
`SafeNavigation.literal_yields_preserve` verifies the resulting
callback sequence, including its final return or exception.

An actual tidy inline was verified with a helper that yields two
parameters. The report names the remaining dispatch premise. At
runtime the call must select the checked helper. A TracePoint check
records the helper actually selected in the CRuby replay. Ordinary
instances select the checked definition, while a subclass selects its
override. The override inspects the block's binding and distinguishes
the same two snapshots. Those owners describe the executions tested.

The verifier also recognizes a helper allocated into a local using a
plain no-argument class construction. It checks the unchanged
allocation, the declared class and its yield-only method.
`SafeNavigation.literal_allocated_driver_preserves` preserves the
allocation step itself, including state changes and exceptions.
The verifier replayed the actual tidy output for this form as well.

The runtime must still resolve the constant, `new` and the helper
method to the checked implementation. A CRuby control replaces the
class's `new` with one that returns a subclass. That subclass inspects
the block's binding and distinguishes the two snapshots. Next check
how to attach runtime method selection as separate evidence, with a
clear distinction between one execution and the general proof.

The source check uses Prism's byte offsets. A UTF-8 variant with a
non-BMP character before the edit and in the frozen literal also
replays. Removing that character from one argument is rejected before
Lean runs.

## Appending through the result of Array.try_convert

[The forward bound](TYPE_BOUNDS.md#a-forward-reference-in-arraytry_convert)
in the first overload controls readable elements. What happens if the
caller writes to the returned array?

```ruby
xs = [1]
ys = Array.try_convert(xs) # $ Array[Integer | String], Integer | String
target = ys
target << ""
xs.fetch(-1).bit_length
```

CRuby returns the original object. Appending the empty string changes
`xs` to `[1, ""]`. The last line raises `NoMethodError`. Using
`target = ys.dup` leaves `xs` equal to `[1]` and returns 1.
The empty string is the value produced by the existing Lean array
checker for a write through the wider type.

### Two ways the write can pass

[The probe](script/array_alias.rb) keeps the same Ruby expressions and
varies only the explicit type application comment. The table shows
the receiver type and whether the checker reports the string append.
It includes a Steep worker that applies the complete list of supplied
arguments to the first bound before comparing it.

| Type arguments | Installed Steep receiver | Installed Steep and Scarp append diagnostic | Experimental Steep receiver | Experimental append diagnostic |
| --- | --- | --- | --- | --- |
| Inferred | Array[Integer] | yes | Array[Integer] | yes |
| Array[Integer], Integer | untyped | no | Array[Integer] | yes |
| Array[Integer \| String], Integer \| String | untyped | no | Array[Integer \| String] | no |

For both explicit lists the installed CLIs issued a type argument hint
at the conversion. The experimental worker retained the wider concrete
element type in the final row. The empty string then satisfied the
declared write contract. RBS::Test accepted the result as
`Array[Integer | String]` and rejected it as `Array[Integer]`.

[The test](test/method/array_alias.rb) checks 12 combinations of
three annotation choices, two alias arrangements and two values.
All 12 conversions returned their input object. Each of the three
shared string writes broke the original type and the subsequent read.
All six copies preserved the original, including cases where the
string violated the copy's own narrow type. The integer control
appended 2 and the subsequent read succeeded in every case.
The checker still inferred Integer for the final expression in all
12 cases, including those where the expression raised.

### When every permitted append is safe

Let A be the source element domain, B the result element domain and U
the later bound parameter. The modeled source starts with a finite
array of A. The target starts with the same elements and is either the
same array or a fresh copy. It appends one value admitted by B.

* [preserves_iff](Rbs/ArrayAlias.lean) proves that every permitted
  append preserves the original element type exactly when sharing
  implies that every B fits A. A fresh copy preserves the original
  for every appended value.
* `check_iff` combines that obligation with the forward bound on
  Array[B] and the requirement that every source array can be read
  as Array[B]. With sharing, the two element domains must accept
  exactly the same values.
* `shared_witness` proves that the violating value returned by
  `Tuple.miss` breaks every initially valid source array when shared.
  This justifies replaying the witness found on an empty array on
  the nonempty input `[1]`.

Lean takes the alias relation as input. CRuby measures it with
`equal?`. The generated checks replay both post-write arrays and
the 24 RBS::Test conformance decisions, including the writes
outside the declared target domain. The universal theorem quantifies
over writes permitted by the target. This model covers a single append
to an ordinary mutable array with stable element meanings.

```sh
lake build
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/array_alias.rb
bundle exec ruby test/method/array_alias.rb
```

Use `--lean` on the report command to inspect the kernel replay.

## The store's length and the guard's length

`xs[1] = 1` needs a length of 1. Below that, the write pads
a nil. `Scores#update` has no guard, so the empty array
becomes `[nil, 1]` and `fetch(0).bit_length` raises
`NoMethodError`. `Scores#update_if_nonempty` returns 0 when
`xs.length < 1`, and the empty array stays `[]`. Both
methods turn `[2]` into `[2, 1]` and return 2.

Scarp reports no diagnostics for the file. The checkout
`f0960e1` and scarp 0.1.0 agree. The checker accepts the
method whose empty input pads a nil.

[LengthGuard](Rbs/LengthGuard.lean) sets the needed length
to the index. `guard_covers_the_store` and `covered` are
the case where the guard provides at least that length.
`guarded_integer_store` is `Array[Integer]` at index 1
with minimum 1. `empty_reaches_the_open_store`,
`open_store` and `open_integer_store` are the unguarded
store, where the empty array remains a witness.

The comparison uses the index and the guard minimum as
given numbers. It does not parse the method. A `clear`
between the guard and the store still sets the minimum
back to 0.

```sh
lake build Rbs.LengthGuard
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
bundle exec ruby script/length_guard.rb /tmp/length-guard.lean
bundle exec ruby test/method/length_guard.rb
```
