# rbs-lean

A Lean 4 checker for Ruby RBS types. It proves when one record type can replace another and gives counterexamples when substitution fails.

The record checker compares **read-only** records with the same keys on both sides.
Each key is a Ruby symbol, such as `:id`.
It distinguishes a missing key from a present `nil`, as `Hash#key?` does.

| RBS | required | nullable | admitted rows |
| --- | --- | --- | --- |
| `{ id: Integer }` | true | false | `{id: n}` |
| `{ id: Integer? }` | true | true | `{id: n}`, `{id: nil}` |
| `{ ?id: Integer }` | false | false | `{id: n}`, `{}` |
| `{ ?id: Integer? }` | false | true | `{id: n}`, `{}`, `{id: nil}` |

Here `n` ranges over all integers. The same four rules apply to `String` fields, with all strings
in place of integers. Even for an optional key, a non-nil value must have the declared scalar type.
A field can also constrain the value to an integer or string literal, or a nonempty union
of [scalar types](#scalar-literals-and-unions). This record check excludes mutation and different key sets.

See the [plan and experiment reviews](PLAN.md) for the scope of each result.

## Build and run

Use Lean 4.24.0 and Lake. The checker has no external dependencies.

```sh
lake build
echo '{"id":"example","source":{"required":false,"nullable":true},"target":{"required":true,"nullable":false}}' | .lake/build/bin/rbs-check
```

```json
{"id":"example","ok":false,"failed":["missing_key","nil_value"],"witness":{}}
```

Send one JSON object per line with exactly the fields shown. The top-level `id` is a request string.
Each field accepts `"type":"Integer"` (the default), `"type":"String"` or a nonempty array
such as `"type":[{"literal":0},{"literal":1}]`. A single literal also needs the array wrapper.
Each failure names a row the source admits and the target rejects.
The checker returns the first witness in this order.

| Failure | Witness |
| --- | --- |
| `missing_key` | `{}` |
| `nil_value` | `{"id":null}` for Ruby `{id: nil}` |
| `scalar_type` | A source value outside the target, e.g. `{"id":2}` for Integer against 0 or 1 |

A valid substitution returns `ok: true`, an empty `failed` array and no witness.
Malformed requests return `error` with the request ID if available, otherwise `null`, and processing continues.

## Scalar literals and unions

Run the same binary with `--scalar` to check whether every value of one expression belongs to another.
Each side is a nonempty array. Use `"Integer"`, `"String"` or `{"literal":value}` with an integer
or string value. Multiple entries form a union. A record field accepts these flat arrays. Standalone queries can also include intersections.

```sh
.lake/build/bin/rbs-check --scalar <<'JSON'
{"id":"ints","source":["Integer"],"target":[{"literal":0},{"literal":1}]}
{"id":"strings","source":["String"],"target":[{"literal":""},{"literal":"s"}]}
{"id":"mixed","source":[{"literal":1},{"literal":"s"}],"target":["String","Integer"]}
JSON
```

```json
{"id":"ints","ok":false,"witness":2}
{"id":"strings","ok":false,"witness":"ss"}
{"id":"mixed","ok":true}
```

[ScalarExpr.lean](Rbs/ScalarExpr.lean) defines membership over all integers and strings.
Each source literal contributes its own value. For a source base type, the checker chooses
an integer with magnitude beyond all integer literals in the target or a string longer than
every string literal there. Such a value can only be accepted through the matching base type,
which covers every value of that kind.

`observations_iff` proves this finite test suffices for any expression, including nested unions.
`checkSpec_iff` proves the decision equivalent to inclusion.
`witness_valid` proves each returned value belongs to the source and falls outside the target.
`witness_some_iff` proves a witness is returned exactly when such a value exists.
[The examples](test/ScalarExpr.lean) include reordered and redundant members, nested unions,
and literals covering the old record samples `0` and `"s"`.

## Multiple keys

Use `fields` on both sides to compare any nonempty set of keys. Each key has its own required and nullable flags.
The checker aligns the two sides by key, so the order may differ.

```json
{"id":"case","source":{"fields":{"name":{"required":true,"nullable":false,"type":"String"},"age":{"required":false,"nullable":true}}},"target":{"fields":{"age":{"required":true,"nullable":false},"name":{"required":true,"nullable":false,"type":"String"}}}}
```

```json
{"id":"case","ok":false,"failed":["age:missing_key","age:nil_value"],"witness":{"name":"s"}}
```

Each diagnostic starts with the key and a colon. Keys are sorted lexicographically.
The first failing key determines the witness. Every other key receives a value of its source type,
using the first branch (the literal itself, `0` for Integer or `"s"` for String). In this example, Ruby `{name: "s"}` fits the source and lacks the required `:age` at the target.
A different set of keys, an empty map, an empty key name or mixed request formats give an input error.
Each JSON object must have unique property names, including in nested fields.
For example, `"x"` and `"\u0078"` name the same key. Repeated names produce an input error
even if their values are identical. A repeated top-level `id` gives `id: null` in the error response.

## What Lean checks

In [Rbs.lean](Rbs.lean), `Spec` defines substitution by inclusion of accepted rows.
The theorems `required_preserved`, `nullable_preserved` and `scalar_preserved` derive the constraints
on key presence, nil and scalar types from that definition. `sample_accepts` proves that each field
admits the chosen sample for its scalar type. If the target also admits the sample,
`ScalarExpr.probe_iff` justifies looking for a distinguishing value in the rest of the source.
`base_iff` recovers the original decision for two base types.
The executable checks the flags and scalar types directly. `checkSpec_iff` proves that it accepts exactly the substitutions satisfying `Spec`.
`failure_iff` proves each diagnostic corresponds to its counterexample.

In [Rbs/Multi.lean](Rbs/Multi.lean), a row assigns an observation to every key.
`Multi.Spec` quantifies over whole rows. `Multi.spec_perm` proves the order of the aligned fields is irrelevant.
`Multi.checkSpec_iff` shows that checking each key independently decides this whole-row contract.
`Multi.failure_witness` proves that every reported field failure extends to a whole-row counterexample.
These two results require `Multi.WellFormed`, meaning each key determines a unique pair of field types.

For an arbitrary list of pairs, `Multi.verdict` checks consistency with `Multi.validate`.
Contradictory pairs for one key produce an input error. Repeating an identical pair satisfies
the consistency rule.

The CLI starts with two independently decoded maps and calls [`Alignment.verdict`](Rbs/Alignment.lean).
`Alignment.Spec` defines substitution on the original maps. For every decoded pair of maps, Lean proves the following.

- `input_error_iff` gives an input error exactly when the key sets differ.
- `aligned_keys`, `aligned_unique` and `aligned_field` show that each key occurs once
  and carries the source and target types stored under that name.
- `verdict_iff` says an empty failure list is equivalent to equal key sets and row inclusion.
- `verdict_witness` proves each diagnostic supplies a row accepted by the original source map
  and rejected by the original target map.

The alignment proof establishes `Multi.WellFormed` directly, saving a second, quadratic consistency check.
Raw JSON decoding remains outside this proof. The CLI checks for duplicate names, empty maps and empty keys
when reading a request. The decoder, witness rendering, Ruby scripts and Steep itself are tested separately.

## Run the core checks

From the repository root, with Lean and Ruby installed, run

```sh
./script/check_core.sh
```

This builds the checker, audits the declarations loaded by the executable,
checks every Lean example in `test/` with warnings as errors, then runs the Ruby CLI corpus.
It needs no external gems. The comparisons with pinned versions of other checkers run separately.

[The audit](script/Audit.lean) calls `Lean.collectAxioms` on every declaration
in `Main` and the imported `Rbs` modules, including private helpers.
It allows only `propext`, `Classical.choice` and `Quot.sound`. A proof hole
introduces `sorryAx`, so the check fails and names the affected declaration.
The audit also requires the main decision and witness theorems to remain present.
It does not check whether the statements still express the intended contract.
Review those statements when changing the model.

[The alignment test](test/Alignment.lean) changes insertion order, removes keys and changes a spelling.
[The validation test](test/Validation.lean) constructs conflicting entries that would otherwise
report a missing-key witness even though every source row has that key.
The CLI test uses Ruby's standard library to exercise all 64 single-key substitutions and 4,096 two-key
substitutions. It also tests four controls (explicit Integer, a required String beside a missing key,
a five-key example and a quoted key) and 22 invalid inputs.

## Compare with Steep

With Ruby 3.4, Steep 2.1.0, RBS 4.2.0 and Prism 2.1.0 installed, run

```sh
ruby script/compare_steep.rb
```

The script generates real Ruby calls and RBS declarations, runs Steep and reports differences.
For one key Steep accepts six substitutions that fail here, three each for Integer and String.
All six pass an optional key to a required key and have the witness `{}`.
For a required `Integer`, reading the absent key yields `nil`, which can break arithmetic.
For a required `Integer?`, a plain `[]` read hides the difference, while `key?` reveals it.
Among 256 two-key Integer substitutions, Steep accepts 63 that the model rejects.
For example, `{ id: Integer, ?age: Integer }` admits `{id: 0}`, which lacks
the required `:age` in `{ id: Integer, age: Integer }`.
The comparison measures agreement with this presence-sensitive interpretation.

## Compare concrete values with RBS::Test

Run the value comparison and the independent method-hook example with the same gems.

```sh
ruby script/compare_runtime.rb
ruby test/runtime/record.rb
```

[Values.lean](script/Values.lean) evaluates `Accepts` directly on four rows
for each of the eight one-key records. The Ruby driver checks the parsed
field and its optionality, then calls `RBS::Test::TypeCheck#value`.
This tests a single argument at a time. Steep's experiment asks whether
every argument of one type can safely be used at another type.

RBS::Test 4.2.0 accepts eight rows rejected by the model.

| Condition | Example signature | Example argument | Cases |
| --- | --- | --- | --- |
| Wrong scalar at a present optional key | `{ ?id: Integer }` | `{id: "s"}` | 4 |
| Explicit nil at an optional non-nullable key | `{ ?id: Integer }` | `{id: nil}` | 2 |
| Missing required nullable key | `{ id: Integer? }` | `{}` | 2 |

The [Ruby example](test/runtime/record.rb) loads [real signatures](test/runtime/sig/record.rbs)
and uses `rbs/test/setup`. It first checks that a required Integer rejects
a string and accepts zero. The three rows above then pass through the hooks.
In this version the record check iterates `fields` and reads each value
with `[]`. The parser stores optional keys in `optional_fields`, which that
loop skips. A missing required key reads as nil on an ordinary empty Hash.
The first two differences point to unchecked optional values. The third
also depends on whether a required key promises presence or only a read result.

## Reduce a static disagreement

```sh
ruby script/compare_steep.rb --reduce
```

For each two-key Integer pair that Steep accepts and Lean rejects,
try both single-key projections, keeping the original key names.
Run both checkers again on those candidates. Then run Steep on the
reduced programs with real method bodies and execute that same Ruby
with the Lean witness and a valid control. Each Steep run includes
a call that must produce an argument type mismatch.

All 63 disagreements reduce to six cases, three for each key spelling.
Two raise `NoMethodError` at `nil + 1`. The other four demonstrate
absent required keys through `key?`. This is minimal by number of keys
in the current nonempty fragment.

[The standalone arithmetic example](test/steep) has no Lean dependency.
With the pinned gems, run these commands from `test/steep`.
Steep reports no type error. The final command intentionally raises.

```sh
steep check -j1
ruby lib/example.rb
```

## Repeat the checker observations

The external checks use a separate bundle. From the repository root on
x86-64 Linux with Ruby 3.4.8 and the Lean toolchain installed, run

```sh
BUNDLE_GEMFILE=test/observations/Gemfile BUNDLE_FROZEN=true bundle install
sh script/check_observations.sh
```

This invokes the comparison scripts with `--check`. It also replays
the argument hooks and the standalone arithmetic example. The
[baseline](test/observations/baseline.rb) checks each external verdict,
so moving a diagnostic between two cases changes the result even when
the counts agree. A change here calls for inspecting the witness and
the checker version. It may indicate a fix upstream. Running the comparison
scripts without `--check` keeps them useful for exploring new differences.

The Verify workflow runs the core and observation checks as separate jobs.
The core requires no checker gems.

## Ask about standalone RBS types

With the observation bundle installed, run the following from the repository root.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/scalars.rb 'Integer' '0 | 1 | 2'
bundle exec ruby script/scalars.rb '0 | "s"' 'Integer | String'
bundle exec ruby script/compare_scalars.rb
```

The first command returns a witness of 3. RBS::Test checks that the
original source accepts it and the target rejects it. The second
substitution succeeds. The adapter reads standalone RBS with the RBS
parser and flattens unions. It interprets unqualified Integer and String
as core classes, with no project aliases or lexical context. Other syntax,
including nil and type arguments, is rejected. The proof starts with
the decoded expression. Parsing, flattening and JSON transport are tested
separately.

The comparison uses 14 types, hence 196 ordered pairs. Steep 2.1.0 and
Lean agreed on the generated calls. RBS::Test 4.2.0 confirmed all 125
negative witnesses. This finite comparison does not establish that the
external checkers agree on other types.

## Check whether an intersection is empty

```sh
bundle exec ruby script/scalars.rb 'String & ("s" | 1)' '"s"'
bundle exec ruby script/scalars.rb 'Integer & String' '0'
bundle exec ruby script/compare_intersections.rb --scarp --reduce
```

Both substitutions succeed. The first source contains `"s"`. The second
contains no value, so it fits every target. The scalar CLI includes
`source_empty` and `target_empty` when either expression uses an
intersection. Each intersection has at least two operands, each itself
a nonempty array of alternatives. This encodes the first query.

```json
{"id":"one","source":[{"intersection":[["String"],[{"literal":"s"},{"literal":1}]]}],"target":[{"literal":"s"}]}
```

[Intersection.lean](Rbs/Intersection.lean) proves that checking each
listed literal and one unlisted value per base type decides inclusion
even for nested unions and intersections. Membership depends only on
the base type and equality to listed literals. The checker determines
emptiness by inclusion in `Integer & String`. Record fields still require
an inhabited scalar domain and reject intersections.

In 324 generated calls, RBS::Test confirmed 186 distinguishing values.
Steep and Scarp both rejected 33 calls accepted by the model, including
20 with empty sources. Reduction deletes operands from both syntax
trees and rechecks the candidates, keeping the direction of the
disagreement and whether the source is empty. The [standalone
example](test/intersection) reproduces the first query. Run
`bundle exec ruby test/intersection/replay.rb` to check both diagnostics
and the RBS::Test argument hooks. A static checker may conservatively
reject a safe argument. The example shows a difference in precision.

## Replay a whole record

Use the same bundle to check standalone records with the same nonempty
set of symbol keys. Each field needs at least one supported non-nil type.
Use `?id` for an optional key and `Integer?` or `Integer | nil` for a
nullable value.

```sh
bundle exec ruby script/records.rb '{ ?id: 0 | 1, kind: "book" }' '{ id: Integer, kind: "book" }'
bundle exec ruby script/records.rb '{ id: Integer, kind: "book" }' '{ kind: "book", id: 0 | 1 }'
```

The first witness is `{kind: "book"}`. The second is `{id: 2, kind: "book"}`.
For each witness, `presence` checks required keys with Ruby's `key?` and
uses RBS::Test for present values. `runtime` runs RBS::Test on the entire
record. These results can differ when a key is optional or nullable.

On 256 ordered pairs with a required `kind: "book"`, all 211 witnesses
passed the presence-aware replay. Steep and Scarp accepted 15 calls that
the model rejected, all with an optional key becoming required.
RBS::Test accepted 130 of the witnesses at the target, consistent with
the [single-key observations](#compare-concrete-values-with-rbstest).
These counts measure different questions, substitution and value membership.

## Compare Scarp with the same calls

With the observation bundle, pass `--scarp` to the generated call comparisons.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/compare_steep.rb --reduce --scarp
bundle exec ruby script/compare_scalars.rb --scarp
bundle exec ruby script/compare_records.rb --scarp
```

The observation suite runs these commands with `--check`. Scarp 0.1.0
and Steep 2.1.0 read the same generated files. Each checker must report a
known argument mismatch. The driver compares the rejected call sites
before reducing a disagreement with the Lean model. A checker failure,
missing diagnostic control or unexpected diagnostic stops the run.

The two implementations agreed on the 320 record cases and 196 scalar
cases. They both accepted the standalone example that raises on an absent
key. Agreement between these checkers therefore leaves the question of
key presence open. This experiment checks the decisions at the generated
calls only, without comparing diagnostic wording.

## Compare a recovered reader with a method parameter

Build with `lake build` and install the [observation bundle](#repeat-the-checker-observations).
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
[Reader.checkSpec_iff](Rbs/Reader.lean) proves that the three successful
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
[Reader.rejection_iff](Rbs/Reader.lean) proves exactly which contracts
reject the value. `Reader.compatible_observation_iff` proves that after
a successful static comparison, all three accept the value precisely
when the saved facts admit it. A finite batch cannot prove that a Rails
reader always returns a value in its declared domain.

See the [live reader and refactoring experiment](READER_DEMO.md)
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

[Reader.lowerBound_iff and Reader.least_iff](Rbs/ReaderEvidence.lean)
show that adjoining the observed values to the saved domain gives
the least candidate. `Reader.possible_iff` proves the necessary and
sufficient test over arbitrary predicates on returns. The adapter
combines one direct inclusion check with the parameter failures
already reported for observations. The original signatures, static
comparison, observation verdict and exit codes stay unchanged.

A positive result gives a lower bound on required coverage. It cannot
rule out further runtime values. A negative result applies when the
rejected value can reach this call. A guard could exclude that value
or the consumer could handle it explicitly. The [live example](READER_DEMO.md)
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

[Reader.guardedPossible_iff](Rbs/ReaderGuard.lean) proves the decision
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
a longer string. [EnumWrite.unrestricted_iff](Rbs/EnumWrite.lean)
proves that the unrestricted writer passes exactly when the reader
admits nil and every known label. `witness_valid` proves that a failed
check supplies an admitted write whose decoded read is rejected.

With the [shop fixture](READER_DEMO.md) and the observation bundle, run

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
[EnumCall.possible_iff](Rbs/EnumCall.lean) proves existence of a
suitable intermediate contract for each writer and policy.
`EnumCall.blocked` proves the witness is admitted by the writer,
forwarded by the selected policy and rejected at the parameter.
The check assumes this path is taken after a successful identity
write. It does not establish reachability, verify a method body or
justify adding a guard that changes behavior.

## Compare unary methods across RBS versions

Can a replacement accept every previously valid argument and keep
each result within the promises made for that same argument?

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/method.rb Process.uid= \
  test/method/process-4.3.0.rbs test/method/process-4.2.0.rbs
```

Pass the replacement first, then the required declaration.
This reads RBS and never invokes the selected method. The excerpts
come from `core/process.rbs` in the two RBS releases. Three singleton
methods, `Process.uid=`, `Process.euid=` and `Process.egid=`, have the
same change. RBS 4.3.0 keeps `(Integer) -> Integer` and adds
`(String) -> String`. All three replacements pass. The reverse direction
fails on a string argument, with the empty string as a model witness.

Combining both arguments into a union and both results into another
union loses information. For argument 0 this flattened declaration
permits an empty string result. The two-branch contract requires an
integer for that argument. This witness distinguishes the contracts
without assuming the method would produce it.

* `substitutable` exits 0. `incompatible` exits 1 with either an
  unsupported argument or a permitted argument/result pair that
  violates the required result. An explicit null result denotes nil.
  `unsupported` exits 2 for an input outside the adapter.
* Select `Owner#name` or `Owner.name` in a flat class or module.
  The adapter requires a unique, directly declared method with one
  mandatory positional parameter per overload. Types use the reader
  fragment. It rejects blocks, keywords, generics, mixins on the owner,
  partial overloading declarations and ambiguous owners.
* The Lean JSONL mode `--method` accepts `id`, `source` (replacement)
  and `target` (required). Each side is a nonempty list of overloads.
  Each overload has `argument` and `result` using the required-field
  encoding of `--observe`.

[Method.probes_iff](Rbs/Method.lean) proves that representatives for
nil, each literal and fresh integers and strings suffice independently
for both inputs and outputs. `Method.witness_none_iff` proves the full
decision and `Method.witness_valid` justifies every failure.
`Method.singleton_iff` recovers argument contravariance and result
covariance. `Method.trans` proves transitivity.

For overlapping overloads the model takes the union of matching
results. It models successful calls only. Overload order, static
inference, exceptions, object identity, effects and actual runtime
method resolution lie outside this claim. Type names and the RBS
extraction are trusted as in the reader adapter.

Run `bundle exec ruby test/method/check.rb` for the corpus. The
observation bundle supplies the full 4.2.0 file. Optionally pass the
path to RBS 4.3.0's `core/process.rbs` to verify both full-file hashes
and the selected declarations against their local excerpts.

## When two overloads match the same argument

Run `bundle exec ruby test/method/overlap.rb` with the observation bundle.
The test reverses the alternatives in this declaration.

```rbs
class Choice
  def pick: (1) -> String
          | (Integer) -> Integer
end
```

| Input | Steep and Scarp, literal first | Integer first | Lean and RBS::Test in both orders |
| --- | --- | --- | --- |
| Literal 1 | String | Integer | Accepted both "example" and 7 |
| Literal 2 | Integer | Integer | Accepted 7, rejected "example" |
| Variable declared Integer | Integer | Integer | Checked the actual values separately |

A separate client calls `pick(1).upcase` in the first order and
`pick(1).bit_length` in the second. Both static checkers report no
errors in the respective client. A test double supplies the result.
RBS::Test checks `Choice#pick` and accepts 7 in the first case and
"example" in the second. Each reaches a missing method in the client.
The double's implementation is outside the static check. Deliberate
negative calls live in a separate probe file with exact diagnostics.

Replacing `(Integer)` with `(2)` removes the overlap. Reordering
those alternatives does not change either literal call. The runtime
hook rejects the unexpected result before it reaches the client.

[Method.of_perm](Rbs/Method.lean) proves that the union policy preserves
substitutability under permutations. `Method.pair_iff` justifies probing
a supported scalar argument by adding one literal argument/result
pair. All sixteen sampled pairs agreed with RBS::Test.
The example exposes the difference between accepting a completed call
and inferring a result before it runs. It does not prove either static
checker follows a first-match rule for every expression.

## Can a caller trust only the first matching result?

The default compares unions on both sides. Use `--first` to compare
the first matching declarations at each exact argument. Use
`--trust-first` on one declaration to check whether an implementation
allowed to return *any* matching result can safely feed consumers relying
only on the first. Both commands retain the existing method exit codes.

```sh
bundle exec ruby script/method.rb --first Process.uid= \
  test/method/process-4.3.0.rbs test/method/process-4.2.0.rbs
bundle exec ruby script/method.rb --trust-first Process.uid= test/method/process-4.3.0.rbs
```

The Process alternatives are disjoint. Both commands pass.
In the overlapping Choice example, the literal-first order gives
`{"argument":1,"result":0}` under `--trust-first`.
The integer-first order gives `{"argument":1,"result":""}`.
The runtime experiment replays both witnesses. A consumer relying on
String calls `0.upcase`, and the consumer relying on Integer calls
`"".bit_length`. Both raise after the Choice hook accepts the value.

[Method.trust_first_iff](Rbs/Method.lean) proves a necessary and
sufficient condition over all modeled consumer types. For every
argument, every consumer accepting the first matching result domain
must also accept all matching results. The first result domain itself
is a rejecting consumer for a failed check. Overlap alone is harmless
when the first result domain already includes every matching result.

JSONL `--method` accepts paired `source_policy` and `target_policy`
fields, each `"first"` or `"union"`. Omitting both preserves the union
default. `Method.Policy.witness_none_iff` and
`Method.Policy.witness_valid` cover all four combinations.
This selects by exact argument value. For a variable declared Integer
that happens to hold 1, static selection can differ.

## Select an overload for a supplied expression type

An exact value and the static type of its expression answer different
questions. Try a literal and a variable typed Integer with the same
consumer requirement.

```sh
bundle exec ruby script/static_call.rb Choice#pick test/method/choice.rbs 1 String
bundle exec ruby script/static_call.rb Choice#pick test/method/choice.rbs Integer String
```

The first call selects index 0 and fits String. The second selects
index 1 and fails with a permitted result of 0. The checker looks for
the first argument domain covering the entire supplied expression type.
It then checks that this clause's result type fits the supplied consumer.
If the only clauses accept 1 and 2 separately, neither covers Integer.

| Status | Exit | Check |
| --- | --- | --- |
| `accepted` | 0 | The selected clause fits the consumer. |
| `incompatible` | 1 | Its result has a distinguishing value. |
| `no_overload` | 1 | No single alternative covers the supplied type. |
| `unsupported` | 2 | The adapter could not establish the requested contracts. |

The JSONL mode `--static-call` takes `id`, a `method` overload list
and two required-field domains, `argument` and `consumer`.
`selected` is a zero-based declaration index or null for no match.
[StaticCall.choose_iff](Rbs/StaticCall.lean) verifies the first covering
clause, and `literal_selection` connects singleton types with exact-value
selection. `accepted_iff` checks all permitted results of the selected
clause. A rejected result is a model witness, with no claim the
implementation will return it.

The command accepts the expression type and consumer requirement as
explicit inputs. The [local edit experiment](READER_DEMO.md#when-the-argument-moves-into-a-local)
supplies the argument independently of the method declaration. It
reads integer literal syntax with Prism or examines a simple local
in a separate environment with the call removed. The consumer
requirement is still supplied by hand.

The same literal node was typed as 1 or Integer by Steep depending
on declaration order. Reusing its observed type as input could make
the comparison circular. The experiment fixes the Ruby bytes across
orders, predicts before reading the contextual types, and verifies
source and RBS digests. All four write or rollback predictions matched
the local edits. `StaticCall.widening_order` proves that widening the
argument type can only keep a selected index, move it later or lose
the match. This does not guarantee preservation of the selected result.
The isolated environment, source extraction and Ruby type inference
remain outside the Lean proof.

## Where does a nested call send its result?

```sh
bundle exec ruby script/nested_call.rb test/method/nested/client.rb test/method/nested/client.rbs
```

In `sink.accept(choice.pick(1))`, the Ruby receiver `sink` is the second
parameter of `Client#consume`. Its RBS type is `::Sink`. The adapter takes
the required type from the sole parameter of `Sink#accept`. It locates
`Choice#pick` by the same positional rule. Reports include the selectors,
zero-based positions, half-open character spans and SHA-256 digests of
the Ruby source (`source_sha256`) and signature (`sha256`).

The fixture fits String. Introducing `key = 1` and passing `key` changes
the selected result to Integer, with 0 as a witness. A sink admitting
both types accepts either form. The [edit test](READER_DEMO.md#an-explicit-sink)
checks both directions.

This command uses the same Lean decision and exit codes as `static_call.rb`.
It reads one unannotated class with a single void instance method.
The two receivers must come from distinct required parameters with
absolute top-level class types. The inner argument is a nonnegative
decimal integer or a fresh local assigned that integer just before
the call. A separate Steep project checks only the normalized assignment
followed by `nil`. Unknown receivers, overloaded sinks and untyped
parameters are unsupported. Parsing, transcription of the assignments,
isolated typing and correspondence of declarations to runtime methods
remain assumptions. The adapter never runs the supplied Ruby.

### Which object receives the call after reassignment?

```sh
bundle exec ruby script/nested_call.rb test/method/nested/aliases.rb test/method/nested/aliases.rbs
```

`saved = sink` followed by `sink = other` keeps the original sink
in `saved`. The report lists the parameters and copies in order.
For `saved.accept(choice.pick(1))` it identifies position 1, which
accepts String. Reversing the assignments gives position 2, which
expects Integer. Giving both parameters the same type hides the
difference from the type checks. The [CRuby test](test/method/origins.rb)
uses object identity to check both orders.

The JSONL mode `--origins` takes a list of distinct parameter names,
ordered `[destination, source]` copies and final local reads.

```json
{"id":"save","parameters":["choice","sink","other"],"copies":[["saved","sink"],["sink","other"]],"reads":["saved","choice"]}
```

Success returns zero-based `positions`, here `[1,0]`. An unbound read,
even in an unused copy, returns `ok: false` with `failed: ["unbound"]`.
The Ruby adapter treats it as unsupported. Empty names and duplicate
parameter declarations are input errors.

[Origins.positions_iff](Rbs/Origins.lean) proves that these positions
are exactly the ones that reproduce execution for every choice of
initial values, including shared references. Only straight-line local
copies precede the optional integer binding. The same origin check
supports [tuple forwarding](TUPLES.md). Mutating a referenced object
requires a separate analysis.

### Would inlining a saved receiver change the call?

```sh
bundle exec ruby script/nested_call.rb --edit test/method/nested/aliases.rb test/method/nested/inlined.rb test/method/nested/aliases.rbs
```

This compares the outer and inner receivers in Ruby evaluation order.
The example returns `changed` and exit code 1. Its witness changes
`[1,0]` to `[2,0]`. The outer call would use the third argument
instead of the second. The difference disappears on a run that passes
the same object twice. The [edit test](READER_DEMO.md#inlining-a-saved-receiver)
also checks equal types with distinct objects.

`preserved` (exit 0) means every assignment of initial references
gives the same receiver list. Both sides must resolve. The two
nested reports retain the independent static checks. Even a pair
of accepted calls can have different origins. The adapter requires
the same client, parameter names, message names, decimal value and
expression kind. Unsupported input exits 2.

JSONL `--origin-edit` takes `id`, `parameters`, and two objects
`before` and `after` containing `copies` and `reads` as above.
Success includes `positions`. A change reports `failed: ["positions"]`
with both lists in `witness`. An unbound read on either side reports
`failed: ["unbound"]` and the Ruby adapter treats the input as unsupported.
[OriginEdit.preserved_iff](Rbs/OriginEdit.lean) proves the universal
comparison. `changed_iff` validates the distinct-position witness and
`shared_inputs` characterizes exactly which assignments hide it.
Only the ordered local reads are compared. The proof does not compare
effects, method bodies or all intermediate local values.

## Can a keyword become a positional argument and still typecheck?

The signature `(?String, ?name: String) -> String` accepts both
`show(name: "tea")` and `show("tea")`. In the second call `name`
gets its default of "none". Both Steep and Scarp accepted the change.

```sh
dir=test/method/binding
bundle exec ruby script/binding_edit.rb "$dir/before.rb" "$dir/positional.rb" "$dir/ticket.rbs"
```

[The binding experiment](BINDINGS.md) compares the Ruby parameters
with RBS and replays two versions of the actual inline command.
[Lean](Rbs/Binding.lean) checks each bound value and whether it was
supplied or defaulted, even for explicit nil. The proof concerns two
concrete calls. Parsing, method bodies and return values remain outside
the proof.

## Can a replacement accept every previous positional and keyword call?

```sh
dir=test/method/binding
bundle exec ruby script/call_shape.rb Ticket#show "$dir/required_name.rbs" "$dir/ticket.rbs"
```

Pass the new declaration first. Making `name:` required breaks
`show("s")`. [Lean](Rbs/CallShape.lean) checks all admitted calls and
the result guarantees for one positional and one keyword parameter.
Omission and a supplied nil are distinct. The [experiment](BINDINGS.md#compare-all-admitted-calls-across-two-signatures)
includes eight replayed witnesses and two methods that share a
signature but return 220 and 200 for `payable(200, tax: 20)`.

## Do two methods compute the same integer?

[The arithmetic checker](ARITHMETIC.md) compares the actual shop bodies.
Lean found `payable(0, tax: 1)`. CRuby confirmed that Invoice returns
1 and Estimate returns 0. Both results satisfy the same RBS.

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/arithmetic.rb Invoice#payable Estimate#payable "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

[Lean](Rbs/Arithmetic.lean) proves that agreement on five calls suffices
for every integer input in this fragment. It covers addition, integer
literals, the amount and a literal keyword fallback. The proof assumes
correct extraction and ordinary integer operations without effects.

[Payable.lean](test/Payable.lean) is a proof file for the actual
`extract-local` edit that saves `tax || 0` in `surcharge`.
[Recheck it with Lean](PROOF_FILES.md) or verify it against the source
and signature files. Changing the fallback to 1 passes Steep and Scarp
but changes `payable(0)` from 0 to 1.

## Can a nonnegative input return nil?

The signature of `Discount#price` permits nil. The [body analysis](PIECEWISE.md)
finds that exactly the negative inputs produce nil. Replacing `amount < 0`
with `amount <= 0` changes the result at zero from 0 to nil.

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/piecewise.rb Discount#price "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

[Lean](Rbs/Piecewise.lean) proves which input signs produce nil and
whether a nonnegative input always gives an Integer. This assumes the
analyzed implementation is called and integer operators behave normally.

## Does the guard work for subclasses?

The [caller](test/method/guarded/probe.rb) calls `price(n).bit_length`
after returning early on negative inputs. The [guard checker](PIECEWISE.md#does-the-caller-guard-cover-every-supplied-implementation)
finds that `Seasonal#price(0)` returns nil even though it has the same
signature as `Discount#price`. Returning early on `n <= 0` covers both.
[Lean](Rbs/GuardedPrice.lean) checks every integer for each supplied
implementation. This assumes the actual dispatch is among them.

After `saved = n` and `n = other`, [the same guard](PIECEWISE.md#which-value-did-the-guard-check)
still protects `price(saved)`. For the original shop method, `price(n)`
now fails the Integer requirement at `n = 0, other = -1`.
[Lean](Rbs/GuardedCopies.lean) traces the argument through local copies
and constructs the initial inputs for a failing call.

[The receiver can change too](PIECEWISE.md#which-receiver-reaches-the-call).
After `saved = discount` and `discount = replacement`, the same
`price(0)` call returns 0 on the saved receiver and nil on its
replacement. [Lean](Rbs/GuardedReceiver.lean) selects the group for the
original parameter behind each read. An omitted subclass can still
break the call. The replay checks that failure explicitly.

[Inherited methods](PIECEWISE.md#which-class-defines-an-inherited-method)
can fail on a class with no method body of its own. For a Holiday
receiver, the checker identifies `Seasonal#price(0)` as the call
returning nil. [Lean](Rbs/PriceLookup.lean) proves that every receiver
in the supplied subtree uses its nearest definition.

## Does the same inherited reader always have the same type?

In [RBS 4.2.0's own declarations](GENERIC_READERS.md), six classes
inherit `SingleEntry#name`. Five return `RBS::TypeName`. GlobalEntry
returns `Symbol`. [Lean](Rbs/GenericReader.lean) selects the argument
bound to the reader's type parameter. The replay checks both `name`
and `decl` against RBS::DefinitionBuilder and CRuby.

```sh
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby script/single_entry.rb
```

[Reordering the parameters](GENERIC_READERS.md#reordering-the-two-type-parameters)
requires updating the six subclasses. Skipping one changes both its
reader types. In a separate control with two identical arguments, both
edit histories produce the same bytes. [Lean](Rbs/ReaderSwap.lean)
distinguishes preserving these concrete types from preserving every
possible pair under the recorded operation.

[Recheck an actual pair of signatures](GENERIC_READERS.md#rechecking-files-and-proof-scope)
with `script/verify_reader_swap.rb`. It reports ambiguous orders when
only the files are available. Supplying an order record also checks the
specified operation for all type arguments. The [example proof](test/SingleEntryProof.lean)
can be replayed directly with Lean.

[The source check](GENERIC_READERS.md#checking-source-edits-one-site-at-a-time)
compares each edited pair and all surrounding text. Lean proves that
the reported options give exactly the same histories as enumerating
the permitted files. The verifier no longer needs to build each one.

## Which object reaches each reader?

[The SingleEntry constructor](ENTRY_CONSTRUCTION.md) accepts three
required keywords. Lean traces each value through its field assignments.
Changing only `@name = name` to `@name = decl` breaks the name reader
even on valid inputs. The replay checks input types, object identity
and result types separately for all six keyword orders.

Changing the assignment to use `decl` and declaring `name: D` together
makes the result match its new type while returning the wrong object.
The [combined check](ENTRY_CONSTRUCTION.md#when-a-type-check-misses-the-wrong-object)
traces the actual source keyword and its type argument. It reports
identity, concrete type equality and matching formal positions separately.

[Class#update](ENTRY_CONSTRUCTION.md#omitted-keywords-and-explicit-nil)
distinguishes omission from an explicit nil. Forwarding the old location
by mistake still passes the type check and declaration equality. JSON
reveals the stale location. Lean proves when two symbolic calls cover
every subset of keywords. CRuby checks all 128 subsets independently.

[RBS::Sorter](ENTRY_CONSTRUCTION.md#two-updates-in-rbssorter) calls
`update` twice on three declaration kinds. A stale array in the first
call can disappear from the final result. Lean distinguishes forwarding
at each call from forwarding at the last one. The test traces all 24
calls in the original and three mutations.

[A nested class](ENTRY_CONSTRUCTION.md#when-the-next-array-depends-on-the-first-result)
exposes a lost recursive result. The second call forwards its local, but
that local now contains the old child. With methods already in order the
written RBS is byte-identical. Reversing the input order reveals the
difference. Lean separates this particular observation from agreement
for every pure continuation.

[Removing the intermediate declaration](ENTRY_CONSTRUCTION.md#removing-an-intermediate-declaration)
preserves final fields in the pure model. The local edit produced equal
RBS and JSON on 90 bundled signatures, with 476 declaration constructions
instead of 952. A subclass initializer exposed changes in publication,
identity and exceptions. The remaining two files hit [a class alias
failure in the unmodified RBS 4.2.0 gem](ENTRY_CONSTRUCTION.md#a-failure-in-the-unmodified-gem).

[A one-line experiment](SORTER_BUCKETS.md) adds the missing array to
the original sorter in isolation. All 92 files now sort and reparse.
The previous 90 successes retain identical RBS and JSON. Lean proves
the bucket properties for an already classified sequence. Applying
the proof assumes the sequence matches Ruby's actual branch choices
and appended values.

[Steep and Scarp](SORTER_BUCKETS.md#what-steep-and-scarp-report) both
report the missing field as a hint on the sorter's inline assertion.
The default threshold hides it. Passing the same hash directly as a
method argument produces an error at the default threshold. The
comparison checks the exact diagnostic spans for both tools.

A separate [Steep 2.1.0 language server replay](GENERIC_READERS.md) uses an emoji before the diagnostic span. The server sends Unicode scalar columns even though the LSP default is UTF-16 in this session. Interpreting the columns as UTF-16 moves both ends of the highlight one position to the left. An ASCII control agrees in both units.

[Alias routing](SORTER_BUCKETS.md#which-alias-reaches-which-branch)
connects the class patterns in Ruby with the RBS class hierarchy.
Class and module aliases reach the missing array. Method aliases take
a different branch. Two scopes reuse the same names with opposite
instance and singleton return types. The replay checks all four signatures.

[Sorting attributes](SORTER_VISIBILITY.md) in RBS 4.2.0 changed 28
of 80 access decisions in the fixtures. The method types stayed the
same. The experiment follows the temporary visibility, the emitted
markers and the alias target, then checks actual calls in Ruby.

[Two candidate edits](SORTER_VISIBILITY.md#comparing-two-local-edits)
show why keeping every temporary visibility is insufficient. Eight
previously public methods become private. Correcting singleton defaults
as well preserves the 80 tested access decisions. The
[Lean replay](test/VisibilityEdit.lean) checks which policy works for
all input and output marker sequences within the three-edit model.

[Omitting redundant modifiers](SORTER_VISIBILITY.md#emitting-only-necessary-modifiers)
reduces the affected files from 67 to one among 90 successful sorts.
The proof checks when omission preserves access at a given output
position. The corpus comparison separately records missing imports
and the difference between declared and runtime access.

[Sorting signatures with `use`](SORTER_USES.md) changed the resolved
`Comment` type from `::Prism::Comment` to `::RBS::AST::Comment` and left
two names unresolved in RBS 4.2.0. Forwarding the directives preserved
all three method types. Lean characterizes when dropping an explicit
binding preserves a reference under fixed fallback lookup.

[An unchanged wildcard import](SORTER_USES.md#when-the-directives-stay-unchanged)
can silently redirect `Gone?` from `::Lib::Gone?` to `::Gone?` when a
class is deleted. A later explicit alias can override the wildcard.
Across ten edits on each of RBS 4.2.0 and 4.3.0, three kept the same
existing target. Lean checks ordered lookup and target existence in
both environments.

[Running `rbs validate`](SORTER_USES.md#what-validation-detects)
on 16 edits per version accepted 9 on 4.2.0 and 11 on 4.3.0. In each
version only 3 kept both the selected declaration and valid explicit
imports. The experiment checks the original clauses too, including a
binding hidden by a later alias.

[A client reading `input.value&.size`](SORTER_USES.md#following-the-result-into-a-client)
expects `Integer?`. When the receiver switched classes, Steep and Scarp
reported a new error only for the change to `String?`. All 18 checks
matched Lean, including a wider consumer and a control that rejects nil.
With an unchanged `Integer?` type, CRuby returned either 7 or 11.

[Type parameter references](TYPE_BOUNDS.md) can survive class deletion.
For `[X < Lib::Gone] () -> X?`, ordinary traversal saw only `X?`.
Validation and both checkers passed even with the missing bound and
a call to the method. Lean characterizes which references a scan must
include to establish existence for any declaration inventory.

[Nested bounds](TYPE_BOUNDS.md#nested-occurrences-in-a-bound) contained
14 occurrences of the deleted name. Checking only root names found one.
Recursive traversal found all 14 on both RBS versions. Comparing name
spans also caught a duplicated Proc argument that masked a missing self
reference while preserving the counts of each name.

[Renaming type parameters](TYPE_BOUNDS.md#renaming-a-variable-at-the-root)
left the root variable in `B < A` unchanged in both RBS versions.
Reopening a class then failed, and a generated `.new` could capture
the class's `A` in a method bound. Applying substitution to the whole
root in a separate worker preserved the selected parameter in 15 cases.

[Explicit type arguments](TYPE_BOUNDS.md#explicit-type-arguments-at-a-constructor-call)
exposed a second issue. Steep compared String with the variable `P`
even when `P` had been supplied as String. After that comparison failed
it used `untyped` for the last parameter. A Float argument then passed
both checkers at the default threshold. Using a fixed String bound
caught it.

[Four isolated Steep runs](TYPE_BOUNDS.md#two-independent-stages)
separated renaming the bound variable from applying the earlier type
arguments. Applying the arguments alone caught all four Float errors
but still disagreed with the source signature on four of 32 calls.
With both changes, all 32 decisions matched. Lean proves why the
shadowing example needs both operations in the model.

[Recovery after an earlier type error](TYPE_BOUNDS.md#recovery-after-a-failed-first-bound)
let six dependent comparisons proceed against `untyped` in the experimental
Steep worker. Three would have failed with the original type argument.
Lean shows why retaining the first result matters and when a fixed
second bound gives independent evidence. Both installed checkers accepted
the method implementation. Four calls without default diagnostics failed
in CRuby before the method returned.

[Three providers with the same signatures](TYPE_BOUNDS.md#where-the-call-fails)
gave different failure sites. Moving an operation onto the second argument
inside the provider left all eight final values or exception receivers
unchanged. Four exceptions occurred before the caller received a value.
Lean distinguishes delivery, the failure site and the final result.

[Array.try_convert in RBS core](TYPE_BOUNDS.md#a-forward-reference-in-arraytry_convert)
refers to U before declaring it in `[A < Array[U], U]`. Ordinary calls
exercised all three overloads. With explicit type arguments, the Steep
worker applying the full list recovered four concrete array results.
Lean checks the first bound for arbitrary finite arrays and constructs
a witness for failure.

[An append through the returned array](ARRAYS.md#appending-through-the-result-of-arraytry_convert)
can break the original element contract. In the Steep worker a wider
concrete result type allowed an empty string to enter an integer array.
A copy protected the original. Lean proves the exact condition for all
permitted appends and checks both arrays in 12 executions.

## Would every previous consumer still accept the edited call?

Keep the method contract fixed and supply the expression types before
and after a proposed edit. No consumer type is needed for this check.

```sh
bundle exec ruby script/static_call.rb --edit Choice#pick test/method/choice.rbs 1 Integer
```

The old selection at index 0 promised String. The new one at index 1
permits the integer 0. This is a counterexample for a consumer expecting
the old result. A particular consumer expecting String or Integer can
still accept both. An index change alone does not imply a failure.

| Status | Exit | Meaning |
| --- | --- | --- |
| `preserved` | 0 | Every previously valid modeled consumer can accept the new result. |
| `incompatible` | 1 | A new permitted result violates the old result domain. |
| `lost_overload` | 1 | The original call resolved but no clause admits the new argument type. |
| `no_baseline` | 2 | The original call did not resolve. There is no preservation claim. |
| `unsupported` | 2 | The adapter could not decode the input. |

JSONL `--static-edit` takes `id`, `method`, `before` and `after`.
The report records zero-based `previous` and `selected` indices.
An unresolved original skips the second check.
[StaticEdit.preserves_iff](Rbs/StaticEdit.lean) proves that checking
against the original selected result suffices for every modeled consumer.
For either failure with a valid original, the theorem `StaticEdit.distinguishing_consumer` proves that an affected consumer exists. These are conditional static checks.
The experiment neither authorizes a rewrite nor proves behavior preservation.

## Check reads and writes on a shared tuple

Passing `[Integer]` to `[Integer | String]` permits all existing reads.
A method can then write `""` at index 0. The caller still expects an
integer. Use the observation bundle to compare the two contracts.

```sh
bundle exec ruby script/tuples.rb read '[Integer]' '[Integer | String]'
bundle exec ruby script/tuples.rb shared '[Integer]' '[Integer | String]'
```

The second query returns a write witness, including the original array,
index and new value. [The proof](Rbs/Tuple.lean) covers fixed lengths and
in-bounds assignments. See [the tuple experiment](TUPLES.md) for the
supported syntax, JSON protocol and a reproducible Ruby failure accepted
by both static checkers.

## Can an array assignment introduce nil?

Even when both sides use `Array[Integer]`, assigning past the end of an array can fill the gap with `nil`. Run this example with the observation bundle.

```sh
bundle exec ruby script/generic_array.rb assign 'Array[Integer]' 'Array[Integer]' 1
```

The command exits with status 1 and gives a counterexample. Starting with `xs = []`, `xs[1] = 1` produces `[nil, 1]`. A guard requiring at least one element prevents this gap only if the array still has at least one element at the write. Calling `xs.clear` in between invalidates that guarantee.

See the [array experiments](ARRAYS.md) for reads, appends, indexed writes and the limits of the length proof.

## Preserve evaluation in indexed assignments and safe navigation

For `receiver()[index()] ||= rhs()`, an expansion can cache the receiver and index to preserve their evaluation order and avoid calling them twice. The Lean model checks results and state, including modeled exceptions. The new locals must be fresh and unobservable to the operations being compared.

Moving an argument outside `receiver&.method(argument())` can run it even when the receiver is nil. With receiver evaluation kept first, the model permits this move only when the skipped argument would return normally and leave observable state unchanged. The [array experiments](ARRAYS.md) describe the assumptions and replays on RBS and Steep source.

## License

[MIT](LICENSE)

---

[Japanese](README.ja.md)
