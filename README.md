# rbs-lean

Can every record of a source type be passed to a method expecting the target type?
This experiment checks **read-only** records with the same keys on both sides.
Each key is a Ruby symbol, such as `:id`.
It distinguishes a missing key from a present `nil`, as `Hash#key?` does.

| RBS | required | nullable | admitted rows |
| --- | --- | --- | --- |
| `{ id: Integer }` | true | false | `{id: n}` |
| `{ id: Integer? }` | true | true | `{id: n}`, `{id: nil}` |
| `{ ?id: Integer }` | false | false | `{id: n}`, `{}` |
| `{ ?id: Integer? }` | false | true | `{id: n}`, `{}`, `{id: nil}` |

Here `n` ranges over all integers. Mutation, extra keys and other RBS types are outside this model.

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
Each failure names a row the source admits and the target rejects.
The checker returns the first witness in order, `{}` for `missing_key` and `{"id":null}` for `nil_value`.
The latter represents Ruby `{id: nil}`, with a symbol key.
A valid substitution returns `ok: true`, an empty `failed` array and no witness.
Malformed requests return `error` with the request ID if available, otherwise `null`, and processing continues.

## Multiple keys

Use `fields` on both sides to compare any nonempty set of keys. Each key has its own required and nullable flags.
The checker aligns the two sides by key, so the order may differ.

```json
{"id":"case","source":{"fields":{"id":{"required":true,"nullable":false},"age":{"required":false,"nullable":true}}},"target":{"fields":{"age":{"required":true,"nullable":false},"id":{"required":true,"nullable":false}}}}
```

```json
{"id":"case","ok":false,"failed":["age:missing_key","age:nil_value"],"witness":{"id":0}}
```

Each diagnostic starts with the key and a colon. Keys are sorted lexicographically.
For the first failing key, the witness omits that key or sets it to `null`, filling every other key with zero.
In this example, Ruby `{id: 0}` fits the source and lacks the required `:age` at the target.
A different set of keys, an empty map, an empty key name or mixed request formats give an input error.
Each JSON object must have unique property names, including in nested fields.
For example, `"x"` and `"\u0078"` name the same key. Repeated names produce an input error
even if their values are identical. A repeated top-level `id` gives `id: null` in the error response.

## What Lean checks

In [Rbs.lean](Rbs.lean), `Spec` defines substitution by inclusion of accepted rows.
The theorems `required_preserved` and `nullable_preserved` derive the two constraints from that definition.
The executable checks flags directly. `checkSpec_iff` proves that it accepts exactly the substitutions satisfying `Spec`.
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

```sh
lake env lean --stdin <<'LEAN'
import Rbs.Alignment
#print axioms Rbs.checkSpec_iff
#print axioms Rbs.failure_iff
#print axioms Rbs.Multi.checkSpec_iff
#print axioms Rbs.Multi.failure_witness
#print axioms Rbs.Multi.validate_iff
#print axioms Rbs.Multi.verdict_spec
#print axioms Rbs.Alignment.input_error_iff
#print axioms Rbs.Alignment.aligned_keys
#print axioms Rbs.Alignment.aligned_unique
#print axioms Rbs.Alignment.aligned_field
#print axioms Rbs.Alignment.verdict_iff
#print axioms Rbs.Alignment.verdict_witness
LEAN
lake env lean test/Validation.lean
lake env lean test/Alignment.lean
ruby test/cli.rb
```

The listed proofs use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.
[The alignment test](test/Alignment.lean) changes insertion order, removes keys and changes a spelling.
[The validation test](test/Validation.lean) constructs conflicting entries that would otherwise
report a missing-key witness even though every source row has that key.
The CLI test uses Ruby's standard library to exercise 16 single-key substitutions, 256 two-key substitutions,
one five-key example, a quoted-key example and 20 invalid inputs.

## Compare with Steep

With Ruby 3.4, Steep 2.1.0, RBS 4.2.0 and Prism 2.1.0 installed, run

```sh
ruby script/compare_steep.rb
```

The script generates real Ruby calls and RBS declarations, runs Steep and reports differences.
For a single key Steep accepts three substitutions that fail here.
All three pass an optional key to a required key and have the witness `{}`.
For a required `Integer`, reading the absent key yields `nil`, which can break arithmetic.
For a required `Integer?`, a plain `[]` read hides the difference, while `key?` reveals it.
Among 256 two-key substitutions, Steep accepts 63 that the model rejects.
For example, `{ id: Integer, ?age: Integer }` admits `{id: 0}`, which lacks
the required `:age` in `{ id: Integer, age: Integer }`.
The comparison measures agreement with this presence-sensitive interpretation.
