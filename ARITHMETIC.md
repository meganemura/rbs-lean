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

## Assumptions

The adapter requires the RBS fragment above with the same keyword name
on both sides. It checks for a unique direct method in a flat class,
a matching Ruby parameter list, literal default and a single supported
expression. It does not resolve dynamic method definitions or verify
that the class is used as written at runtime. The external RBS supplies
the types. Translation through Prism and RBS is trusted.

The proof assumes ordinary mathematical integers and built-in Integer
addition. It excludes redefined operators, effects, exceptions, machine
resource limits, and other numeric classes. Equality is about the
returned integer. The Ruby observations are finite tests of the
translation and these assumptions.
