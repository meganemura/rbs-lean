# Do two methods compute the same integer?

The shop's `Invoice#payable` adds `tax || 0` to `yen`.
`Estimate#payable` returns `yen` unchanged. Both declare
`(Integer, ?tax: Integer?) -> Integer`. The
[signature comparison](BINDINGS.md#compare-all-admitted-calls-across-two-signatures)
therefore succeeds in both directions.

With the observation bundle and a neighboring shop checkout, run

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/arithmetic.rb Invoice#payable Estimate#payable "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

The result is `different`. The following witness is a call admitted by
both signatures. The [shop test](test/method/shape_shop.rb) replays the
actual arguments in CRuby and checks the arguments and results with
RBS::Test. Invoice returns 1 and Estimate returns 0.

```json
{"positional":0,"keyword":{"name":"tax","value":1},"before":1,"after":0}
```

The command takes two selectors followed by a Ruby file and an RBS
file. Append a second pair of files to compare different versions.
For each method it reports the parsed computation and both SHA-256
digests. The adapter reads the source without executing it.

| Status | Exit | Meaning |
| --- | --- | --- |
| `equivalent` | 0 | Equal modeled results for every admitted call. |
| `different` | 1 | The witness gives an argument list and the two results. |
| `unsupported` | 2 | The adapter cannot establish the required shape. |

## Why five inputs suffice

The accepted expressions are the positional argument, integer literals,
a keyword with an integer fallback such as `tax || 0`, and sums of
these expressions. The keyword default can be nil or an integer.
Omission uses that default. Explicit nil uses the expression's fallback.
In Ruby, zero is truthy and keeps its own value.

| Amount | Keyword | Information obtained |
| --- | --- | --- |
| 0 | omitted | Constant term when the default runs |
| 0 | nil | Constant term for an explicit nil |
| 0 | 0 | Constant term for an integer keyword |
| 1 | 0 | Together with the previous row, the amount coefficient |
| 0 | 1 | Together with the third row, the keyword coefficient |

[The Lean proof](Rbs/Arithmetic.lean) proceeds by induction on the
expression. `positional` shows that the coefficient of the amount is
independent of the keyword, so it can be recovered once. `keyword`
shows that the explicit integer case is affine in the keyword.
`observations_iff` then covers **all integers**, including negative
ones. `irredundant` exhibits a pair of methods for each row that differ
only on that row among these five. It makes no minimality claim about
other possible input sets.

`calls_iff` and `call_injective` relate the inputs to exactly the calls
admitted by the [RBS model](Rbs/CallShape.lean). `agreement_iff` gives
the decision for those calls and `witness_valid` guarantees unequal
modeled results on failure.

## JSON Lines

The binary accepts one comparison per line with `--arithmetic`. The
following example is self-contained and does not need the shop.

```json
{"id":"price","name":"tax","before":{"default":null,"body":["+","amount",{"or":0}]},"after":{"default":null,"body":"amount"}}
```

`name` is the shared keyword label. Each body is `"amount"`, an integer,
`{"or":n}` for the keyword with fallback n, or `["+",a,b]` for a binary
sum. A different result reports `failed: ["result"]`. An omitted
keyword is absent in the witness. A supplied nil has a null value.

## A local extracted from Invoice

The [integration test](test/method/arithmetic_edit.rb) asks the editing
tool to extract `tax || 0` as `surcharge`, then inline it again.
The extracted body in the actual output is

```ruby
surcharge = tax || 0
yen + (surcharge)
```

The final expression after inlining is `yen + ((tax || 0))`.
The two edits preserve the modeled integer result for every admitted
call. [Payable.lean](test/Payable.lean) contains the proof for the
extraction. See [how to recheck a proof file](PROOF_FILES.md) for
the difference between checking the theorem and verifying it against
the Ruby and RBS inputs.

A computation may have a `let` initializer in addition to its default
and body. Only the body can use `"local"`. For example, one line for
`--arithmetic` comparing the original and extracted forms is

```json
{"id":"extract","name":"tax","before":{"default":null,"body":["+","amount",{"or":0}]},"after":{"default":null,"let":{"or":0},"body":["+","amount","local"]}}
```

[ArithmeticLocal](Rbs/ArithmeticLocal.lean) evaluates the initializer
once and gives the saved integer to each local read. Structural
induction proves that substituting the pure initializer at every read
gives the same integer. This permits reuse of the five observations,
including for a body with multiple reads. An initializer cannot read
the new local, change a parameter or call an arbitrary method.

The test verifies proof files in both directions against the actual
output bytes. Twelve calls per version also agree in CRuby. Deliberately
changing the initializer to `tax || 1` passes Steep and Scarp but breaks
`payable(0)`. CRuby reproduces the predicted change from 0 to 1.
Issuing a proof for this mutation fails and the original proof no
longer matches the input.

## Assumptions

The adapter requires the RBS fragment above with the same keyword name
on both sides. It checks for a unique direct method in a flat class,
a matching Ruby parameter list, a literal default and a supported
result expression optionally preceded by one fresh local assignment. It does not resolve dynamic method definitions or verify
that the class is used as written at runtime. The external RBS supplies
the types. Translation through Prism and RBS is trusted.

The proof assumes ordinary mathematical integers and built-in Integer
addition. It excludes redefined operators, effects, exceptions, machine
resource limits, and other numeric classes. Equality is about the
returned integer. The Ruby observations are finite tests of the
translation and these assumptions.
