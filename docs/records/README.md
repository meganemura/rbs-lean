# Record and scalar checker

[Project overview](../../README.md)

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

See the [plan and experiment reviews](../../PLAN.md) for the scope of each result.

## Build and run

Use Lean 4.36.0 and Lake. The checker has no external dependencies.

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

[ScalarExpr.lean](../../Rbs/ScalarExpr.lean) defines membership over all integers and strings.
Each source literal contributes its own value. For a source base type, the checker chooses
an integer with magnitude beyond all integer literals in the target or a string longer than
every string literal there. Such a value can only be accepted through the matching base type,
which covers every value of that kind.

`observations_iff` proves this finite test suffices for any expression, including nested unions.
`checkSpec_iff` proves the decision equivalent to inclusion.
`witness_valid` proves each returned value belongs to the source and falls outside the target.
`witness_some_iff` proves a witness is returned exactly when such a value exists.
[The examples](../../test/ScalarExpr.lean) include reordered and redundant members, nested unions,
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

In [Rbs.lean](../../Rbs.lean), `Spec` defines substitution by inclusion of accepted rows.
The theorems `required_preserved`, `nullable_preserved` and `scalar_preserved` derive the constraints
on key presence, nil and scalar types from that definition. `sample_accepts` proves that each field
admits the chosen sample for its scalar type. If the target also admits the sample,
`ScalarExpr.probe_iff` justifies looking for a distinguishing value in the rest of the source.
`base_iff` recovers the original decision for two base types.
The executable checks the flags and scalar types directly. `checkSpec_iff` proves that it accepts exactly the substitutions satisfying `Spec`.
`failure_iff` proves each diagnostic corresponds to its counterexample.

In [Rbs/Multi.lean](../../Rbs/Multi.lean), a row assigns an observation to every key.
`Multi.Spec` quantifies over whole rows. `Multi.spec_perm` proves the order of the aligned fields is irrelevant.
`Multi.checkSpec_iff` shows that checking each key independently decides this whole-row contract.
`Multi.failure_witness` proves that every reported field failure extends to a whole-row counterexample.
These two results require `Multi.WellFormed`, meaning each key determines a unique pair of field types.

For an arbitrary list of pairs, `Multi.verdict` checks consistency with `Multi.validate`.
Contradictory pairs for one key produce an input error. Repeating an identical pair satisfies
the consistency rule.

The CLI starts with two independently decoded maps and calls [`Alignment.verdict`](../../Rbs/Alignment.lean).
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

[The audit](../../script/Audit.lean) calls `Lean.collectAxioms` on every declaration
in `Main` and the imported `Rbs` modules, including private helpers.
It allows only `propext`, `Classical.choice` and `Quot.sound`. A proof hole
introduces `sorryAx`, so the check fails and names the affected declaration.
The audit also requires the main decision and witness theorems to remain present.
It does not check whether the statements still express the intended contract.
Review those statements when changing the model.

[The alignment test](../../test/Alignment.lean) changes insertion order, removes keys and changes a spelling.
[The validation test](../../test/Validation.lean) constructs conflicting entries that would otherwise
report a missing-key witness even though every source row has that key.
The CLI test uses Ruby's standard library to exercise all 64 single-key substitutions and 4,096 two-key
substitutions. It also tests four controls (explicit Integer, a required String beside a missing key,
a five-key example and a quoted key) and 22 invalid inputs.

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

[Intersection.lean](../../Rbs/Intersection.lean) proves that checking each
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
example](../../test/intersection) reproduces the first query. Run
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
the [single-key observations](../checker-comparison/README.md#compare-concrete-values-with-rbstest).
These counts measure different questions, substitution and value membership.

---

[Japanese](README.ja.md)
