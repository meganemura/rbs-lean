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

## When a type check misses the wrong object

The [combined check](Rbs/ConstructedReader.lean) traces a field to
its source keyword before selecting a type argument. It compares
the variable declared for **that source** with the variable declared
for the reader. For example, after `@name = decl` the value came from
the decl keyword. The input type to compare with the reader is D.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/constructed_reader.rb
bundle exec ruby test/method/constructed_reader.rb
```

The [driver](script/constructed_reader.rb) creates private copies of
the gem signatures and parses the original constructor or a single
assignment change. It checks the inherited constructor and reader
types against RBS::DefinitionBuilder. The [test](test/method/constructed_reader.rb)
also executes the isolated class bodies, checks the input values and
compares each observed object and result type with the prediction.

For GlobalEntry the first four cases use `N = Symbol` and
`D = AST::Declarations::Global`. Read the columns independently.

| Case | Value assigned to @name | Reader type | Correct object | Concrete types equal | Same formal slot |
| --- | --- | --- | --- | --- | --- |
| Original | name | N | Yes | Yes | Yes |
| Reader declaration changed | name | D | Yes | No | No |
| Assignment changed | decl | N | No | No | No |
| Both changed | decl | D | No | Yes | Yes |
| Equal-type control | name | D | Yes | Yes | No |

In the fourth case the reader returns a Global declaration and the
new signature promises exactly that type. The object still came from
the wrong keyword. In the last case both type arguments are Symbol.
The control supplies two distinct symbols. The type change is invisible
at this instantiation and matters for other argument lists.

The five variants cover 60 generic reader projections across six
subclasses and two readers. The runtime check observed 9,470 reads.
For the equal-type control it replaced the 51 GlobalEntry samples
with one synthetic instance whose two values satisfy the changed
constructor contract. The fixed context alias stays outside the
two-variable comparison.

### Reading the result

`--constructed-reader` takes one reader and its constructor projection.
Here is the case where both declarations and assignments were changed.

```json
{"id":"GlobalEntry#name","owner":"SingleEntry","parent":"SingleEntry","formals":["N","D"],"arguments":["Symbol","Global"],"constructor":{"parameters":["name","decl"],"writes":[["@name","decl"],["@decl","decl"]],"readers":["name","decl"]},"reader":"name","inputs":{"name":"N","decl":"D"},"output":"D"}
```

The result reports `source: "decl"`, `same_type: true` and
`failed: ["routing"]`. A `slot` failure means the actual source and
the reader use different formal positions. The combined `ok` requires
both correct routing and matching slots. Concrete equality is reported
separately. The executable treats resolved type expressions as opaque
values.

### The precise guarantees

* `from_source` and `identity_iff` characterize the object returned for
  every keyword order and assignment of input values.
* `transfer_iff` quantifies over all interpretations of the actual type
  arguments as predicates on values. Under **every** interpretation,
  conformance of the source value implies conformance of the returned
  value exactly when the selected type arguments are equal. For one
  particular interpretation, subtyping can allow additional cases.
* `all_arguments_iff` proves equality at every instantiation of the
  same arity exactly when the selected formal positions coincide.
* `reader_sound` combines these results. Given correct routing,
  matching slots and a conforming source input, the immediate reader
  returns that exact object and satisfies the declared result predicate.

This last statement replaces a general compatibility assumption with
a proved sufficient condition for these two generic readers. It retains
the input conformance premise. The tests use RBS::Test for the
particular Ruby interpretation. Lean does not verify RBS::Test, the
parsers or the consistency of arbitrary external RBS environments.

## Omitted keywords and explicit nil

RBS 4.2.0's `RBS::AST::Declarations::Class#update` builds a fresh
declaration. Each of its seven optional keywords defaults to a reader on
the old declaration. The method passes the bound locals to
`self.class.new`. For a parsed declaration with a source location,
`decl.update` retains that location and `decl.update(location: nil)`
clears it.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/keyword_update.rb
bundle exec ruby test/method/keyword_update.rb
```

The [driver](script/keyword_update.rb) extracts the defaults, forwarded
expressions, required constructor keywords, field assignments and readers
with Prism. It checks the resolved method owners and compares the seven
optional input types with the required constructor types and reader
results by name. It uses two declarations from RBS::Parser and supplies
nil for the replacement location. All 128 subsets of the keywords produced
the expected 896 reader identities in CRuby. The driver also checks that
the old readers still return their original objects. RBS::Test checks
the actual inputs, updated object and returned values.

The [regression](test/method/keyword_update.rb) installs a fixed mutation
of the method on an isolated subclass inheriting the same constructor.
It changes `location: location` to `location: self.location`. The method
ignores an explicit nil in all 64 affected calls. Both results conform
to the declared types. The gem's `==` omits location, so even the good and
bad results compare equal. Their JSON representations differ in location
for exactly those calls. The installed gem remains unchanged.

### Why two symbolic calls suffice

[KeywordUpdate](Rbs/KeywordUpdate.lean) tags each source as either a
supplied keyword or a reader on the old receiver. A supplied value can
itself be nil. The JSON Lines interface accepts one projection and a
list of supplied keys. Here is the stale location in isolation.

```json
{"id":"stale","constructor":{"parameters":["location"],"readers":["location"],"writes":[["@location","location"]]},"defaults":{"location":"location"},"forward":{"location":["old","location"]},"supplied":["location"]}
```

Pass the line to `.lake/build/bin/rbs-check --keyword-update`. The reported
source is `["old","location"]`. Both `ok` and `universal` are false.
With `"supplied":[]`, only `ok` becomes true. Forwarding the local with
`["local","location"]` makes both judgments true for either call.
The sources appear in reader order.

* `replay` recovers the results of the constructor from these tags for
  arbitrary values and any permutation of its keyword arguments.
* `matches_iff` relates `ok` to correct replacement and retention of all
  reader values for this set of supplied keys.
* `extremes_iff` relates `universal` to correctness for every subset.
  Supplying every key checks that each result comes from the right
  local. Omitting every key then checks that local's default. A local
  tests only its own presence, so these two checks cover every mixture.

The proof assumes stable, pure old readers and a fixed constructor with
direct assignments followed by immediate reads. It takes already evaluated
input values. It does not prove freshness, parse Ruby, verify runtime
dispatch through `self.class.new`, or model defaults that depend on another
keyword. The driver accepts only the pinned declaration class and rejects
changes outside its update method. Tests of the actual receiver, owner and
returned object check these assumptions on the fixtures only.

## Two updates in RBS::Sorter

In RBS 4.2.0, `Sorter#sort_decl` handles Class, Module and Interface
declarations. It maps over the members recursively and stores the resulting
array in `members`. The sender then calls
`decl = decl.update(members: _ = members)`. It reads that result, prepares
a second array and ends with `decl.update(members: _ = members)`.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/sorter.rb --proof | cmp - test/Sorter.lean
lake env lean test/Sorter.lean
bundle exec ruby test/method/sorter.rb
```

[UpdatePair](Rbs/UpdatePair.lean) treats an object as the values returned by
its readers. `call_iff` uses the constructor model above. `compose` proves
that when the second call uses the first result as its receiver, every
other reader retains the original value and the updated field holds the
second argument. The two arguments can be arbitrary values.

At each call the sender can pass the current local or read the previous
array from the receiver. `preserves_iff` characterizes when the results
match the **local at the point of each call** for all values. A correct
last result requires the second local. Correct results at both points
require both locals. The [generated Lean file](test/Sorter.lean) applies
this theorem separately to the three constructors, defaults and
forwarding maps projected from the gem. The [driver](script/sorter.rb)
checks the declaration layouts before generating these terms.

The [test](test/method/sorter.rb) exercises each declaration kind on two
methods named `z` and `a`. The three mutations run in isolated subclasses
of Sorter. They use `decl.members` at one or both sites. All arguments,
returned declarations and reader values passed RBS::Test.

| First argument | Second argument | First array matches local | Final array matches local | Observed order |
| --- | --- | --- | --- | --- |
| local | local | yes | yes | a, z |
| previous | local | no | yes | a, z |
| local | previous | yes | no | z, a |
| previous | previous | no | no | z, a |

For the 24 updates in these 12 runs, TracePoint records the receiver and
local on the calling line, the actual argument and owner on entry, and
the returned object on exit. Identity checks link the first return to
the second receiver and the second return to the result of `sort_decl`.
The sender projection accepts only the two specified argument changes
and checks the remaining bytes against the installed source.

The proof assumes stable readers, the projected update implementation
and no intervening changes to those readers. The three observed owners
do not establish exhaustive runtime dispatch. Sorting correctness is
neither required nor proved. In particular the second local can depend
on the first result. Matching that local does not imply that two runs
compute the same array. The table describes these flat examples only.

## When the next array depends on the first result

The second call can receive exactly the current local even if an earlier
edit changed how that local was computed. [UpdatePair](Rbs/UpdatePair.lean)
now compares two runs with the same original readers, first arguments
`x` and `y`, and a shared pure function `next` that computes the second
argument from the intermediate members. Both second calls forward that
argument correctly.

* For a fixed `next` and observation `view`, `sameAfter_iff` proves that
  the final observations agree exactly when
  `view (next x) = view (next y)`.
* If the observation can distinguish at least two results,
  `allContinuations_iff` proves that agreement for **every** pure
  continuation is equivalent to `x = y`. Given different inputs,
  a continuation can choose a distinguishable output for each.
  A particular sorter may erase the difference.

The [three generated theorems](test/Sorter.lean) instantiate this second
claim for the member field on Class, Module and Interface. The choice
of value domain determines what equality means. Array references can
represent identity. Method names can represent a coarser observation.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby test/method/nested_sorter.rb
```

The [nested experiment](test/method/nested_sorter.rb) changes the first
argument only, at every recursion depth. It uses Class and Module parents,
each with one nested class and two methods. The [trace](test/method/sorter_trace.rb)
records each invocation separately. Both versions return a new child with
methods in order `a, z`. The parent's recursive map contains that child
in both runs. The changed first call then selects the original child.
That object remains in the second local, the second argument and the
returned parent.

| Initial child order | Original output | Edited output | RBS::Writer bytes |
| --- | --- | --- | --- |
| z, a | a, z | z, a | differ |
| a, z | a, z | a, z | identical |

The test reparses the emitted signatures to check the observed order.
Across eight runs it follows sixteen declaration frames and 32 updates.
The shared purity assumption in Lean is a model boundary. The trace
checks specific object links and writer output. It provides no proof of
the sorter algorithm, purity, or behavior for other runtime owners.

## Removing an intermediate declaration

One local experiment deletes the first update and reads the mapped
array directly. The final update still runs, this time on the original
receiver. The installed RBS gem is unchanged.

```diff
 members = decl.members.map { |m| sort_decl m }
-decl = decl.update(members: _ = members)
 ...
-decl.members.inject(:public) do |current_visibility, member|
+members.inject(:public) do |current_visibility, member|
 ...
 decl.update(members: _ = members)
```

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/sorter.rb --direct
bundle exec ruby script/sorter.rb --proof | cmp - test/Sorter.lean
lake env lean test/Sorter.lean
bundle exec ruby test/method/direct_sorter.rb
```

The [adapter](script/sorter.rb) checks the two exact edits against the
installed source. Prism checks the local binding and the remaining
update. The [regenerated Lean file](test/Sorter.lean) includes the two
source hashes and the three constructor projections. Lean verifies the
projected programs. The extraction and file comparison remain trusted.

### What is preserved

[UpdatePair.bypass_iff](Rbs/UpdatePair.lean) compares the reader values
of the two-update and one-update results. Given the original mapped
array `a`, direct input `b` and one shared pure continuation `next`,
agreement of all final reader values is equivalent to
`next a = next b`. For every such continuation, agreement holds exactly
when `a = b`. The direct edit supplies `a` in both cases.

This is a local property conditional on the same mapped input and the
checked constructor and reader behavior. It assumes successful pure
operations. The proof does not establish recursive equivalence, allocation
identity, the dispatch targets in a running process or the serialized
bytes. The following checks supply separate evidence.

The [CRuby comparison](test/method/direct_sorter.rb) covers three flat
and two nested declarations. It checks the actual owner, receiver,
returned fields and nested child identity. Both RBS::Writer output
and JSON matched. Deleting only the first update while still reading
`decl.members` broke both nested examples.

| RBS 4.2.0 inputs with successful runs | Files or cases | Original constructions | Edited constructions |
| --- | ---: | ---: | ---: |
| Flat and nested fixtures | 5 | 14 | 7 |
| Bundled signatures with equal RBS and JSON | 90 | 952 | 476 |

The counts measure calls to the Class, Module and Interface declaration
initializers. Each bundled signature is parsed separately for each run.
Two of the 92 bundled files raised before writing in both versions.

### What changes

A child of the declaration Class can inherit `update` and override
`initialize`. The inherited method constructs `self.class`, which reaches
that override. One test publishes the newly constructed objects. The
original publishes two and returns the second. The edit publishes one
and returns the first. The method order is identical. Another override
raises for an intermediate declaration that starts with method `z`.
The original raises while the edit returns a declaration ordered `a, z`.
The field result alone cannot justify this edit on arbitrary receivers.

### A failure in the unmodified gem

Both `sig/ast/ruby/annotations.rbs` and `sig/ast/ruby/members.rbs` contain
a nested class alias. RBS 4.2.0's original sorter attempts to append the
alias to `partitioned[:other_decls]`. That key has no initial array.
The [three-line example](test/method/sorter_alias.rbs) reproduces the
same `NoMethodError` on the unmodified gem without loading this project.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby -rrbs -rrbs/sorter -rpathname -e '
  decl = RBS::Parser.parse_signature(File.read(ARGV.fetch(0))).last.first
  RBS::Sorter.new(Pathname(".")).sort_decl(decl)
' test/method/sorter_alias.rbs
```

This command is expected to fail at `lib/rbs/sorter.rb:131`. The
regression checks the exception receiver and method, the class alias
being processed and the missing key for both versions.
