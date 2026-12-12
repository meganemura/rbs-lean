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
