# Which parameter receives the value?

```ruby
def show(data = "jam", name: "none")
  name
end
```

The RBS signature `(?String, ?name: String) -> String` permits both a
positional argument and a keyword. The [original](test/method/binding/before.rb)
assigns `name = "tea"` before calling `show(name:)`.

| Call | data | name | Default evaluated | CRuby return |
| --- | --- | --- | --- | --- |
| `show(name:)` | "jam" | "tea" | data | "tea" |
| `show(name: "tea")` | "jam" | "tea" | data | "tea" |
| `show("tea")` | "tea" | "none" | name | "none" |

Steep and Scarp accepted all three files. The [fixture test](test/method/binding.rb)
instruments separate copies of the two defaults to see which runs. If both
defaults are "tea", the bound values coincide but different defaults run.

## Compare two calls

Use the observation bundle described in the README, after `lake build`.

```sh
dir=test/method/binding
bundle exec ruby script/binding_edit.rb "$dir/before.rb" "$dir/keyword.rb" "$dir/ticket.rbs"
bundle exec ruby script/binding_edit.rb "$dir/before.rb" "$dir/positional.rb" "$dir/ticket.rbs"
```

The report contains SHA-256 digests for both Ruby sources and the
signature, the extracted `request` and the Lean `check`.

| Status | Exit | Interpretation |
| --- | --- | --- |
| `preserved` | 0 | Both calls bind the same values with the same explicit or default origin. |
| `changed` | 1 | Both bind successfully but a value or origin differs. |
| `invalid_call` | 1 | At least one call fails to bind under the model. |
| `unsupported` | 2 | The adapter could not establish the fixture shape. |

The Ruby adapter parses one class containing two instance methods,
the unchanged target and a zero-argument caller. It matches the
positional and keyword parameters to a single RBS declaration. Each
slot can be required or optional. Ruby and RBS must agree about
optionality and the keyword name. Only literal defaults are allowed.
The caller may bind one local to a literal before the direct call.
Literals are integers, UTF-8 strings and nil. Argument splats, extra
parameters, blocks, aliases and forwarding are outside this experiment.
A single top-of-file frozen string literal directive is accepted.
The adapter never executes the given Ruby.

## Lean input and proof

The executable accepts one JSON object per line with `--binding-edit`.

```json
{"id":"Ticket#show","positional":{"domain":{"required":true,"nullable":false,"type":"String"},"default":"jam"},"name":"name","keyword":{"domain":{"required":true,"nullable":false,"type":"String"},"default":"none"},"before":{"keyword":{"name":"name","value":"tea"}},"after":{"positional":"tea"}}
```

An omitted slot default makes that parameter required. An omitted
argument asks for the default. A present JSON null supplies nil.
The inner `domain` describes the value once bound, so its field
is always required. A wrong label, missing required argument or
out-of-domain **bound** value yields `failed: ["invalid_call"]`.
An unused default is not checked. The command does not establish
that all calls to this method are valid.

[Binding.bind_iff](Rbs/Binding.lean) checks the positional slot, the
keyword label and its slot. Each result records either `given` or
`default`. The preservation theorem requires a common binding, and
`same_arguments` recovers the supplied values and their locations
from that binding. A change returns `failed: ["bindings"]` with both
bindings and `same_values` in the witness. `defaults_hide_iff` proves
that moving a single keyword value to the positional slot can leave
both values unchanged exactly when both defaults equal that value.

Parsing, translation and runtime dispatch remain trusted. This checks
the parameter bindings for two concrete calls. The Lean model omits
object identity, effects, method bodies and return values.

## Replay the actual edit

The integration test runs the command in a temporary project, requires
the exact expected output bytes, checks both inputs against the same
RBS bytes and uses `TracePoint(:call)` to read both locals. It executes
only the fixed fixtures. Use the corresponding checkout's locked bundle.

```sh
BUNDLE_GEMFILE=../tydy/Gemfile bundle exec ruby test/method/binding_inline.rb ../tydy
```

The corrected checkout at `5524f01` preserved the keyword. To replay
the older behavior, use a separate checkout at `c1ddd11` and append
`--expect-legacy` to the command. That version emitted the positional
form. Both reported a checked write. The fixture freezes string literals.
Without the directive both tested versions refused the edit because
inlining a mutable string may create a new object.
