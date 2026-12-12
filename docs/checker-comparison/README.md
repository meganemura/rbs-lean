# Compare Steep, Scarp and RBS::Test

[Project overview](../../README.md)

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

[Values.lean](../../script/Values.lean) evaluates `Accepts` directly on four rows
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

The [Ruby example](../../test/runtime/record.rb) loads [real signatures](../../test/runtime/sig/record.rbs)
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

[The standalone arithmetic example](../../test/steep) has no Lean dependency.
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
[baseline](../../test/observations/baseline.rb) checks each external verdict,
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

---

[Japanese](README.ja.md)
