# From constructor keywords to readers

RBS 4.2.0 defines `RBS::Environment::SingleEntry` in
`lib/rbs/environment.rb`. Its six direct subclasses inherit this code.

```ruby
attr_reader :name
attr_reader :context
attr_reader :decl

def initialize(name:, decl:, context:)
  @name = name
  @decl = decl
  @context = context
end
```

The reader order differs from the parameter order. The correspondence
uses keyword and field names. The [generic reader check](GENERIC_READERS.md)
determines the declared result types for each subclass. This experiment
checks how values reach those readers immediately after construction.

## Reproduce the comparison

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/entry_construction.rb
bundle exec ruby test/method/entry_construction.rb
```

The [driver](script/entry_construction.rb) parses the installed Ruby
source with Prism, checks the required keyword names and readers in
`sig/environment.rbs`, and resolves the inherited methods using
RBS::DefinitionBuilder. It checks three separate properties.

| Question | Evidence |
| --- | --- |
| Does each constructor input satisfy its declared type? | RBS::Test checks each supplied value against the instantiated keyword type. |
| Does the reader return the object supplied for its keyword? | Lean checks the field assignments for arbitrary values. CRuby compares objects with `equal?`. |
| Does each returned value satisfy its declared type? | RBS::Test checks the value against the independently obtained reader type. Lean gives a conditional implication from input conformance and type compatibility. |

The run used 957 entries from the core and gem signatures, including
one added module alias to exercise all six subclasses. The seed values
came directly from the stored fields. The driver checked 2,871 inputs
and constructed fresh objects for all six keyword orders. All 5,742
constructions passed. The 17,226 reads passed both identity and result
type checks. These are observations for the installed gem and inputs.

## What Lean proves

[KeywordReaders](Rbs/KeywordReaders.lean) treats the input as a map
from keyword to an already evaluated value. Local parameters and
instance variables use separate names. A write replaces the previous
value. The reader for a key reads the field of the same name.

* `reorder` proves that permuting the required keyword names leaves the
  result unchanged for a fixed map of values.
* `sources_iff` traces the stored values back to their input names.
  Matching all reader names is necessary and sufficient for returning
  the corresponding values on every keyword order and every value map.
* `counterexample` shows that using distinct keyword names as values
  reveals any incorrect correspondence in the untyped model.
* `reader_type` proves that the returned value satisfies its result
  predicate when the routing check succeeds, the values satisfy the
  input predicates and each relevant input predicate implies the
  corresponding result predicate.

The last two premises are distinct. A successful routing check alone
does not establish a type judgment. This proof assumes standard keyword
binding and ordinary `attr_reader` behavior. It excludes side effects
while evaluating arguments, overrides, later writes and reflective changes.
Prism and RBS extraction and the interpretation of types are trusted.

### A failed assignment

The [regression test](test/method/entry_construction.rb) changes only
`@name = name` to `@name = decl` in the isolated class. With valid
GlobalEntry inputs, the name reader now returns a declaration object
and fails the Symbol check. A later `@name = name` restores the result.
All three bodies run on every keyword order.

The test separately passes an invalid string for the name keyword to
the correct body. It returns the same string, so identity succeeds while
the input and output type checks fail. Two additional controls outside
the GlobalEntry type contract demonstrate why one example can be
misleading. Passing the same object for both keywords hides the error.
Passing two distinct but equal strings reveals it through identity.

### JSON Lines

Send this example to `.lake/build/bin/rbs-check --keyword-readers`.

```json
{"id":"entry","parameters":["name","decl","context"],"keywords":["decl","context","name"],"writes":[["@name","decl"],["@decl","decl"],["@context","context"]],"readers":["name","context","decl"]}
```

The result reports `failed: ["routing"]` and
`sources: ["decl","context","decl"]` in reader order. A missing or extra
keyword yields `failed: ["keywords"]`. Malformed layouts, unknown fields,
uninitialized reads and duplicate names are input errors. The command
checks names and assignment order. It accepts no runtime type claims.
