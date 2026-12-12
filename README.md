# rbs-lean

Can every record of a source type be passed to a method expecting the target type?
This experiment checks one **read-only** key, the Ruby symbol `:id`.
It distinguishes a missing key from a present `nil`, as `Hash#key?` does.

| RBS | required | nullable | admitted rows |
| --- | --- | --- | --- |
| `{ id: Integer }` | true | false | `{id: n}` |
| `{ id: Integer? }` | true | true | `{id: n}`, `{id: nil}` |
| `{ ?id: Integer }` | false | false | `{id: n}`, `{}` |
| `{ ?id: Integer? }` | false | true | `{id: n}`, `{}`, `{id: nil}` |

Here `n` ranges over all integers. Mutation, extra keys and other RBS types are outside this model.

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

## What Lean checks

In [Rbs.lean](Rbs.lean), `Spec` defines substitution by inclusion of accepted rows.
The theorems `required_preserved` and `nullable_preserved` derive the two constraints from that definition.
The executable checks flags directly. `checkSpec_iff` proves that it accepts exactly the substitutions satisfying `Spec`.
`failure_iff` proves each diagnostic corresponds to its counterexample.
The JSON adapter, Ruby scripts and Steep itself are outside the proofs.

```sh
printf 'import Rbs\n#print axioms Rbs.checkSpec_iff\n#print axioms Rbs.failure_iff\n' | lake env lean --stdin
ruby test/cli.rb
```

Both proofs use only Lean's standard `propext` axiom.
The CLI test uses Ruby's standard library to exercise all 16 substitutions and seven invalid inputs.

## Compare with Steep

With Ruby 3.4, Steep 2.1.0, RBS 4.2.0 and Prism 2.1.0 installed, run

```sh
ruby script/compare_steep.rb
```

The script generates real Ruby calls and RBS declarations, runs Steep and reports differences.
On these versions Steep accepts three substitutions that fail here.
All three pass an optional key to a required key and have the witness `{}`.
For a required `Integer`, reading the absent key yields `nil`, which can break arithmetic.
For a required `Integer?`, a plain `[]` read hides the difference, while `key?` reveals it.
The comparison measures agreement with this presence-sensitive interpretation.
