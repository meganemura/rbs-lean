# Reader contracts and enum values

[Project overview](../../README.md)

## Compare a recovered reader with a method parameter

Build with `lake build` and install the [observation bundle](../checker-comparison/README.md#repeat-the-checker-observations).
The local fixture keeps the relevant lines of a generated shop signature,
three saved attributes and a consumer taking one String.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/reader.rb Order#status ProductCode#describe \
  test/reader/facts.json test/reader/order.rbs test/reader/consumer.rbs
bundle exec ruby script/reader.rb Order#note ProductCode#describe \
  test/reader/facts.json test/reader/order.rbs test/reader/consumer.rbs
```

The enum `"pending" | "paid" | "shipped"` fits the parameter.
The second command exits 1. A present `nil` is a possible return of
`Order#note` and is rejected by the String parameter.
Look for `"included":false,"counterexample":null` in `reader_to_parameter`.
A successful inclusion omits the counterexample key.

| Status | Exit | Meaning |
| --- | --- | --- |
| `compatible` | 0 | The read domains agree and every such value fits the parameter. |
| `reader_mismatch` | 1 | The saved facts and generated signature differ in at least one direction. Inspect both inclusion checks first. |
| `incompatible` | 1 | The domains agree and the consumer rejects the supplied counterexample. |
| `unsupported` | 2 | The input could not establish the three contracts. No inclusion verdict was issued. |

The adapter batches three ordinary one-field requests.
A required field models a return, so absence is impossible.
[Reader.checkSpec_iff](../../Rbs/Reader.lean) proves that the three successful
inclusions are equivalent to equality of the two read domains and
acceptance of every recovered return by the parameter.
After agreement, `Reader.rejected_consumer` proves the first failure
witness belongs to both read domains and fails the parameter check.

### Assumptions of the reader adapter

* The facts projection accepts formats 10 and 17. It selects a unique model by
  `name` in `models`, then a unique persisted attribute by `name` in
  `attributes`. It uses a parsed `reads` type and adds nil when `null`
  is true. Missing recovery for the selected read is an error.
  Duplicate JSON keys and conflicting virtual attributes are rejected.
  The adapter does not validate unrelated metadata or write types.
* The RBS files use flat, unique class and interface declarations.
  The model's final include is `::Model::_Record`. A unique ordinary
  instance method in this interface returns the reader type.
  The consumer class directly declares one required positional argument.
  Overloads, aliases defining the chosen name, private sections,
  prepends, directives and nested declarations are unsupported.
  Earlier absolute concern includes and external ancestors are trusted
  to leave the selected contracts in effect. Unqualified String and
  Integer denote the built-ins. The adapter assumes no external shadows.
* Types are Integer, String, their literals, unions and nullable variants
  with at least one scalar alternative. The checker does not infer a
  type from `untyped`, a missing fact or a nominal application class.

The JSON result records `scope: saved_read_domains_only` and SHA-256
digests of the three input byte strings. These pin what was compared.
Parsing, extraction, the correspondence to a call site and the accuracy
of the facts are outside Lean's proof. Ruby and Rails are never loaded
from the supplied project. A persisted row can still produce nil through
an enum reader, even when its database column forbids NULL.

Run `bundle exec ruby test/reader/check.rb` to repeat the CLI cases.
For the original six-model shop layout, pass the directory containing
`.railscan/facts.json` and `sig/railscan/` to
`bundle exec ruby test/reader/coverage.rb SHOP_ROOT`.
Each persisted attribute is tested against the same example parameter.
This measures coverage of the adapter and does not assert any calls exist.

## Test observed reader values

Supply a JSON object with a matching `reader` and a nonempty
`observations` array. Each entry has a unique nonempty string `id`
and an explicit `value` of type integer, string or null.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/observe_reader.rb Order#status ProductCode#describe \
  test/reader/facts.json test/reader/order.rbs test/reader/consumer.rbs \
  test/reader/observations.json
```

The example exits 1. The static comparison stays `compatible`.
The value `"paid"` passes all three checks. Each observed nil fails
`facts`, `generated` and `parameter`. For a nullable note passed to
the same consumer, nil fails only `parameter`. A batch containing
only a string note passes even though the static comparison fails.

The result keeps the complete `static` report and adds the
`observations_sha256` digest and each value's `ok` and `failed`.
Its outer status and exit code refer only to the supplied observations.
`observed_acceptance` exits 0, `observed_rejection` exits 1 and
`unsupported` exits 2. Empty batches, duplicate IDs, missing values
and unsupported types yield no partial verdict. Names and digests
identify the supplied data. Collection and provenance remain trusted.

The adapter runs `rbs-check --observe` with one JSON line per observation.
Each line contains `id`, `value` and three required record fields named
`facts`, `generated` and `parameter`.
[Reader.rejection_iff](../../Rbs/Reader.lean) proves exactly which contracts
reject the value. `Reader.compatible_observation_iff` proves that after
a successful static comparison, all three accept the value precisely
when the saved facts admit it. A finite batch cannot prove that a Rails
reader always returns a value in its declared domain.

See the [live reader and refactoring experiment](../../READER_DEMO.md)
for the Rails reproduction and a separate local refactoring proof.

## Can any reader type fit the consumer?

The same observation command includes an `evidence` report.
A candidate return type must admit the saved read domain and every
supplied observation. Can such a type fit the parameter at an
unguarded call? For the status example the report is

```json
{
  "possible": false,
  "facts_to_parameter": { "included": true },
  "rejected_observation_ids": ["new_nil", "changed", "persisted_outside_enum"]
}
```

The saved enum alone fits String. A single nil rules out every
candidate that includes it. This holds even if the generated signature
changes. An unseen string outside the enum would still fit String.
For a nullable note, `facts_to_parameter` already fails with a nil
counterexample even when the only sample is a string.

[Reader.lowerBound_iff and Reader.least_iff](../../Rbs/ReaderEvidence.lean)
show that adjoining the observed values to the saved domain gives
the least candidate. `Reader.possible_iff` proves the necessary and
sufficient test over arbitrary predicates on returns. The adapter
combines one direct inclusion check with the parameter failures
already reported for observations. The original signatures, static
comparison, observation verdict and exit codes stay unchanged.

A positive result gives a lower bound on required coverage. It cannot
rule out further runtime values. A negative result applies when the
rejected value can reach this call. A guard could exclude that value
or the consumer could handle it explicitly. The [live example](../../READER_DEMO.md)
also shows how a string-keyed update can introduce an unmapped enum
value through a generated overload.

## Check a conditional call on one captured value

The observation report also evaluates this specific scenario.

```ruby
value = order.status
consumer.describe(value) if value
```

In `if_captured_truthy`, the inclusion check uses the truthy part of
the saved domain. `skipped_observation_ids` names the samples that
skip the call. `rejected_observation_ids` names forwarded samples
that fail the parameter. The status example yields `possible: true`
and skips all three nil samples. Zero and the empty string both pass
the guard in Ruby. An integer still fails a String parameter.

[Reader.guardedPossible_iff](../../Rbs/ReaderGuard.lean) proves the decision
for every value in the lower bound. `Reader.captured_safe` requires
that the successful read returns a value in this bound.
The condition and call must use that same value. No general Ruby
source analysis, reachability check or behavior preservation follows.
The guard can skip calls that would otherwise have effects or raise.

Writing `consumer.describe(order.status) if order.status` reads twice
on the truthy path. A first read of `"paid"` can be followed by nil.
`Reader.repeated_iff` proves exactly when both forms select the same
argument and leave the same state in the model. After a truthy first
read, reading again must produce the same value and leave state unchanged.
The model compares scalar contents. Distinct mutable Ruby strings can
have equal contents. Run `ruby test/reader/guard.rb` to exercise the
difference, including changed values, read counts and object identity.

## Check a string enum after a write

Suppose one selected attribute is written with a string. Assume the
write succeeds, stores that exact string and no other write intervenes.
Every known, non-null string label decodes to itself. Every other stored
string decodes to nil. Does every input allowed by a writer lead to a
value admitted by the generated reader?

```sh
.lake/build/bin/rbs-check --enum <<'JSON'
{"id":"keyword","labels":["paid"],"writer":["paid"],"reader":{"required":true,"nullable":false,"type":[{"literal":"paid"}]}}
{"id":"string_key","labels":["paid"],"writer":"String","reader":{"required":true,"nullable":false,"type":[{"literal":"paid"}]}}
JSON
```

The first input passes. The second produces the witness
`{"written":"unmapped","read":null}`. Both `labels` and a finite
`writer` are nonempty arrays of distinct strings. Writer `"String"`
ranges over all modeled strings. The checker tests each known label
and one provably fresh string. If "unmapped" is a label, it constructs
a longer string. [EnumWrite.unrestricted_iff](../../Rbs/EnumWrite.lean)
proves that the unrestricted writer passes exactly when the reader
admits nil and every known label. `witness_valid` proves that a failed
check supplies an admitted write whose decoded read is rejected.

With the [shop fixture](../../READER_DEMO.md) and the observation bundle, run

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
shop=../railscan/test/fixture/shop
bundle exec ruby script/enum_writer.rb Order#status \
  "$shop/.railscan/facts.json" "$shop/sig/railscan/order.rbs"
```

The adapter reads the selected enum's `values` from facts in format 10 or 17,
the reader and the two `update_columns` overloads in `_Record`.
It checks explicit string values for one key. For a keyword it projects
the string literals from a union of strings and symbols. For the
`::Hash[::String, untyped]` overload it considers all strings.
The command exits 1 for `inconsistent`, 0 for `consistent` and 2 for
`unsupported`. The generated reader and its matching labels admit the
keyword writes. A string-keyed write of "unmapped" gives the nil witness.

The projection excludes symbol and nil inputs, other columns, omitted
keys, integer-backed enums, nonidentity mappings and storage errors.
Facts provide the label names alone. They cannot establish the assumed
mapping, absence of database constraints or successful storage for
every input. The live demo checks the actual identity mapping, both
valid writer forms and the concrete counterexample. The shop CI job
repeats it against pinned projects and runs both static checkers on the
complete shop signatures. The proof covers the decoded transition only.

## Follow a decoded write to a parameter

With the same shop setup, the following checks whether any intervening
reader contract can pass all decoded values to the selected consumer.

```sh
bundle exec ruby script/enum_call.rb Order#status ProductCode#describe \
  "$shop/.railscan/facts.json" "$shop/sig/railscan/order.rbs" test/reader/consumer.rbs
```

The `static` and `writes` reports retain their own verdicts and digests.
`calls` checks the decoded values against the parameter directly and
under the single captured truthiness guard. The outer status concerns
only the direct call across both writer forms. It exits 0 for
`direct_possible`, 1 for `direct_blocked` and 2 for `unsupported`.

| Parameter | Keyword | String key | String key with guard |
| --- | --- | --- | --- |
| `String` | passes | nil from "unmapped" | passes |
| `String?` | passes | passes | passes |
| `"pending" \| "paid"` | "shipped" | nil from "unmapped" | "shipped" |

Making only the generated reader nullable fixes the transition for
the string key. It leaves every cell of this table unchanged.
[EnumCall.possible_iff](../../Rbs/EnumCall.lean) proves existence of a
suitable intermediate contract for each writer and policy.
`EnumCall.blocked` proves the witness is admitted by the writer,
forwarded by the selected policy and rejected at the parameter.
The check assumes this path is taken after a successful identity
write. It does not establish reachability, verify a method body or
justify adding a guard that changes behavior.

---

[Japanese](README.ja.md)
