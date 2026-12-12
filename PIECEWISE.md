# When can an Integer result be nil?

The shop method `Discount#price` declares `(Integer) -> Integer?`.
Its body distinguishes three ranges.

```ruby
def price(amount)
  return nil if amount < 0
  return 0 if amount == 0
  amount + 1
end
```

The signature permits nil on any input. The body returns nil exactly
on negative inputs, assuming the ordinary meaning of Integer operators.
In particular, every nonnegative input produces an Integer.

## Check the shop method

Use the repository's observation bundle and the trusted shop checkout.

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/piecewise.rb Discount#price "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

This returns `status: analyzed`, `nil_signs: ["negative"]` and
`nonnegative_safe: true`. The report includes the parsed computation
and SHA-256 digests of its Ruby source and RBS declaration file.

Append a second Ruby path and RBS path to compare two versions of
the same method. Repeat the RBS path when the signature has not changed.
The two reports then appear in `before` and `after`. A successful
analysis or an equivalent comparison exits 0. A witnessed difference
exits 1. Unsupported input exits 2.

| Change | nil inputs | Nonnegative inputs always give integers | Witness |
| --- | --- | --- | --- |
| Reverse the two disjoint tests | Negative | Yes | Equivalent |
| Change the first condition to `amount <= 0` | Negative and zero | No | 0 returns nil instead of 0 |
| Change the first return from nil to 0 | None | Yes | −1 returns 0 instead of nil |

The [shop replay](test/method/shape_shop.rb) runs both differences
on the real fixture and its mutations. The [isolated test](test/method/piecewise.rb)
also checks a client that calls `price(n).bit_length` after returning
early on negative inputs. Steep and Scarp reported a missing method
at that use site for all three implementations tested. The signature
alone permits nil. CRuby succeeds on zero for the original and raises
`NoMethodError` for the version using `<=`.

## What is proved

[Piecewise.select_same](Rbs/Piecewise.lean) proves that all inputs of
the same sign select the same branch. This includes overlapping tests
and early returns of nil. A branch yields either nil or an integer
expression with a constant and a linear coefficient. Two adjacent
inputs determine both coefficients. Zero is a separate case.

Consequently `observations_iff` proves that equality at −1, −2, 0, 1
and 2 is equivalent to equality on **every integer**. `witness_valid`
checks a distinguishing input. The independent `nil_iff` theorem
characterizes all nil-producing signs. `consumer_iff` relates
`nonnegative_safe` to an Integer consumer on every nonnegative input.
`calls_iff` and `permitted` connect the model to the unary RBS contract.

The [Lean example](test/Piecewise.lean) instantiates the model of
the shop method and proves the nil condition for all integers.
The source extraction is tested separately. The proof assumes the
chosen implementation is actually called. Subclass overrides, dynamic
dispatch, effects, exceptions and redefined integer operators can
invalidate that assumption or change the semantics.

## JSON Lines

Use `--piecewise` with the compiled checker. This request changes the
first guard so the method returns nil on zero.

```json
{"id":"price","before":{"guards":[{"test":"<","result":null},{"test":"==","result":0}],"last":["+","amount",1]},"after":{"guards":[{"test":"<=","result":null},{"test":"==","result":0}],"last":["+","amount",1]}}
```

Each guard tests the amount against zero using `<`, `<=`, `==`, `!=`,
`>=` or `>`. The first matching guard returns its result. Otherwise
the method returns `last`. Results are null, integers, `"amount"` or
binary sums of integer expressions. Different results give
`failed: ["result"]` and a witness with `amount`, `before` and `after`.
The Ruby adapter accepts a single positional parameter, direct
conditional returns and a final expression. Only comparisons against
literal zero are supported. It never executes supplied source.

## Does the caller guard cover every supplied implementation?

The [caller](test/method/guarded/probe.rb) returns early on negative
inputs, then calls `discount.price(n).bit_length`. Its [signature](test/method/guarded/probe.rbs)
gives the receiver type `::Discount`. The [methods](test/method/guarded/price.rb)
have matching [signatures](test/method/guarded/price.rbs) and disagree at zero.

```sh
dir=test/method/guarded
bundle exec ruby script/guarded_price.rb "$dir/probe.rb" "$dir/probe.rbs" "$dir/price.rb" "$dir/price.rbs"
```

The example exits 1 with this witness.

```json
{"selector":"Seasonal#price","amount":0,"result":null}
```

| Supplied candidates | Early return | Result on zero |
| --- | --- | --- |
| Discount | `n < 0` | Safe. The price is 0. |
| Discount, Seasonal | `n < 0` | Unsafe. Seasonal returns nil. |
| Discount, Seasonal | `n <= 0` | Safe. The caller skips the price call. |

The [CRuby replay](test/method/guarded_price.rb) observes the defining
class with TracePoint and verifies the failed call on nil. Steep and
Scarp report `Ruby::NoMethod` on both guarded uses. The [shop replay](test/method/shape_shop.rb)
adds only the Seasonal subclass to the existing pricing files in memory.

### How the check works

[GuardedPrice.witness_none_iff](Rbs/GuardedPrice.lean) proves that an
absent witness is equivalent to an Integer result for every listed
method and every integer that reaches the call. A single representative
per sign suffices because the guard and nil outcome are constant within
a sign. `witness_valid` identifies the implementation by its exact list
index and proves that the reported amount reaches a nil return.
`dispatch_safe` allows the implementation to depend on the receiver and
input, provided every dispatch at a reached call is covered.

The `--guarded-price` JSON Lines mode takes a comparison against zero and
a nonempty array of methods using the format above. This example reports
`failed: ["nil_result"]` and `witness: {"index":1,"amount":0}`.
Indices start at zero.

```json
{"id":"probe","guard":"<","methods":[{"guards":[{"test":"<","result":null}],"last":0},{"guards":[{"test":"<=","result":null}],"last":1}]}
```

### What to check before relying on a result

The [adapter](script/guarded_price.rb) requires an isolated caller with
distinct required parameters, an early return of 0 and a call on the
receiver or a copy of it. Integer and receiver locals may be copied
between the guard and the call as described below. The adapter gets
the receiver class from the matching RBS position and checks the Integer
inputs and result. It requires matching files of top-level classes
and an explicit implementation at the root of each relevant tree.
Subclasses can override the method or inherit it. The adapter rejects
mismatched parent classes. The report includes character spans, extracted bodies
and file hashes. Safe exits 0, unsafe exits 1 and unsupported exits 2.

The theorem assumes correct source extraction, ordinary Integer operations
and a receiver and arguments satisfying the caller's signature. It does
not discover additional implementations outside the supplied files.
Reopening classes, singleton methods, mixins, refinements or later changes
can invalidate coverage. A witness demonstrates a possible failure for
one supplied implementation. Whether production code can reach that
implementation on that input is a separate question.

## Which value did the guard check?

The [saved](test/method/guarded/saved.rb) and [rebound](test/method/guarded/rebound.rb)
callers share a [signature](test/method/guarded/copies.rbs). Both execute
the same assignments. Only the final argument differs.

```ruby
return 0 if n < 0
saved = n
n = other
discount.price(saved).bit_length  # or discount.price(n).bit_length
```

Use the original shop implementation for this comparison.

```sh
dir=test/method/guarded
shop=../tydy/test/fixtures/shop
bundle exec ruby script/guarded_price.rb "$dir/saved.rb" "$dir/copies.rbs" "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
bundle exec ruby script/guarded_price.rb "$dir/rebound.rb" "$dir/copies.rbs" "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

The saved case passes. The second exits 1 and reports this witness.

```json
{"selector":"Discount#price","amount":-1,"result":null,"inputs":{"n":0,"other":-1}}
```

At entry, zero passes the guard. The two locals then hold 0 and −1.
The [shop replay](test/method/shape_shop.rb) observes 0 for the saved
call and a missing method on nil for the rebound call. Giving both
parameters zero hides the difference. The [isolated test](test/method/guarded_price.rb)
also traces the actual arguments and checks the warnings from Steep
and Scarp. Both report a possible missing method on both reads.

[GuardedCopies.witness_none_iff](Rbs/GuardedCopies.lean) quantifies over
all integer argument vectors and supplied implementations. It uses
[Origins.execute_map](Rbs/Origins.lean) to relate the final read to an
initial parameter. If the guard checked that parameter, the original
guard applies. Otherwise any integer can reach the call because the
parameters are independent. The checker covers both half-lines.
`witness_valid` proves that the constructed inputs get past the guard,
execute the given copies and pass the failing amount to the selected
implementation.

For JSON Lines, the optional `flow` field in `--guarded-price` looks like this.

```json
{"parameters":["n","other"],"checked":"n","copies":[["saved","n"],["n","other"]],"reads":["n"]}
```

Each copy lists destination first. There is exactly one final read. The
checker returns its zero-based `origin` in the Integer parameter list.
On failure the witness includes `inputs` in that same order. The Ruby
adapter maps those values back to names. Its `site.amount.position`
refers to the original RBS parameter list including the receiver.

The model allows straight-line copies of existing Integer locals. It
rejects unbound reads, conditional assignments, arithmetic in the copies
and mixing receivers with integers. Input correlations such as a guarantee
that both arguments are always equal are outside this contract.

## Which receiver reaches the call?

The [saved receiver](test/method/guarded/saved_receiver.rb) and
[rebound receiver](test/method/guarded/rebound_receiver.rb) take
`(::Discount, ::Special, Integer)`. Both classes declare
`price: (Integer) -> Integer?`.

```ruby
return 0 if n < 0
saved = discount
discount = replacement
saved.price(n).bit_length  # or discount.price(n).bit_length
```

Combine the shop implementation with the independent
[Special class](test/method/guarded/special.rb) in temporary files.

```sh
dir=test/method/guarded
shop=../tydy/test/fixtures/shop
out=$(mktemp -d)
cat "$shop/lib/pricing.rb" "$dir/special.rb" > "$out/methods.rb"
cat "$shop/sig/pricing.rbs" "$dir/special.rbs" > "$out/methods.rbs"
bundle exec ruby script/guarded_price.rb "$dir/saved_receiver.rb" "$dir/receivers.rbs" "$out/methods.rb" "$out/methods.rbs"
bundle exec ruby script/guarded_price.rb "$dir/rebound_receiver.rb" "$dir/receivers.rbs" "$out/methods.rb" "$out/methods.rbs"
```

The first check passes. The second selects `Special#price` from the
second parameter, even though the receiver variable is still named
`discount`. Its witness is 0. The [CRuby test](test/method/guarded_price.rb)
traces the receiver object and method owner. Both static checkers warn
at both uses of `bit_length`.

[GuardedReceiver.select_iff](Rbs/GuardedReceiver.lean) relates the
selected parameter index to the final receiver for **all** initial
objects. `witness_none_iff` checks every supplied implementation of
that receiver across the Integer copy program. `witness_valid` locates
a failing method within that group. The adapter separates receiver
and Integer copies, preserving their respective order. It rejects
a local used in both roles. This extraction remains trusted.

`dispatch_safe` additionally assumes that the actual implementation is
in the selected group. The test deliberately supplies only Discount
and Special, then passes an instance of an omitted subclass, Seasonal.
The saved receiver is still the first argument, yet its price at zero
is nil. Including Seasonal in the input files makes the checker produce
the corresponding witness.

The distinction also matters in RBS 4.3.0. The
[outer CLI](https://github.com/ruby/rbs/blob/v4.3.0/lib/rbs/cli.rb#L1311)
defines `RBS::CLI#run_diff(argv, library_options)`. Its
[nested command](https://github.com/ruby/rbs/blob/v4.3.0/lib/rbs/cli/diff.rb#L57)
can dispatch to `RBS::CLI::Diff#run_diff(diff)`. The owners there
have different argument counts. The two price owners here agree on
both argument and result types. Their behavior still differs.
The CLI example is a comparison outside the price checker's syntax.

### Receiver groups in JSON Lines

With `flow` present, replace `methods` with `dispatch` to supply one
nonempty group per receiver parameter in order. The two programs must
use disjoint local names. This request returns `receiver_origin: 1`,
`origin: 0` and a witness with method index 0 in the **second** group.

```json
{"id":"move","guard":"<","flow":{"parameters":["n"],"checked":"n","copies":[],"reads":["n"]},"dispatch":{"parameters":["discount","replacement"],"copies":[["saved","discount"],["discount","replacement"]],"reads":["discount"],"groups":[[{"guards":[],"last":0}],[{"guards":[{"test":"==","result":null}],"last":1}]]}}
```

## Which class defines an inherited method?

[Holiday](test/method/guarded/holiday.rb) inherits from Seasonal, which
overrides Discount's price. The [caller signature](test/method/guarded/holiday_probe.rbs)
specifies Holiday. The receiver is a Holiday and the implementation
belongs to Seasonal.

```sh
dir=test/method/guarded
out=$(mktemp -d)
cat "$dir/price.rb" "$dir/holiday.rb" > "$out/methods.rb"
cat "$dir/price.rbs" "$dir/holiday.rbs" > "$out/methods.rbs"
bundle exec ruby script/guarded_price.rb "$dir/probe.rb" "$dir/holiday_probe.rbs" "$out/methods.rb" "$out/methods.rbs"
```

This exits 1 with a witness naming both classes.

```json
{"receiver":"Holiday","selector":"Seasonal#price","amount":0,"result":null}
```

The [CRuby comparison](test/method/price_lookup.rb) checks
`instance_method(:price).owner` and calls the client at zero. It covers
all four combinations of child and grandchild overrides. Removing
the Seasonal override or adding a safe Holiday override makes the
Holiday caller pass. A caller accepting Seasonal must still account
for Seasonal itself even if Holiday overrides the method.

The [Lean model](Rbs/PriceLookup.lean) takes a list of class declarations
with parents first. `compile_valid` proves that successful compilation
retains the entire ordered inventory, with unique names and every
parent present. `lookup_iff` proves agreement with the nearest-definition
rules. `routes_iff` and `candidates_iff` identify exactly the receivers
and implementations in the target subtree. `covered` supplies the
method membership premise for a represented receiver. `declared_owner`
and `route_at` link lookup and a reported index back to the definition
and receiver.

In `--guarded-price`, a hierarchy can replace any plain array of
implementations in `methods` or in a dispatch group. A null class body
means the class inherits the method. A null branch result still means
a return value of nil.

```json
{"id":"holiday","guard":"<","methods":{"target":"Holiday","classes":[{"name":"Discount","parent":null,"body":{"guards":[],"last":0}},{"name":"Seasonal","parent":"Discount","body":{"guards":[{"test":"<=","result":null}],"last":1}},{"name":"Holiday","parent":"Seasonal","body":null}]}}
```

The response's `routes` follow declaration order, restricted to the target
and its descendants. Each entry records receiver and owner. The witness
index addresses this filtered list. A missing or cyclic parent, duplicate
class, undefined root method or unknown target is an input error.

The adapter trusts Ruby and RBS extraction, requires matching
non-generic parents and rejects mixins and missing declarations for
overrides. It assumes ordinary single inheritance. The proof covers
classes in the supplied hierarchy. The [omitted subclass experiment](#which-receiver-reaches-the-call)
continues to show why runtime coverage is a separate assumption.
