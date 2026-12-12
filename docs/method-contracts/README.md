# Call binding and method contracts

[Project overview](../../README.md)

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

[Method.probes_iff](../../Rbs/Method.lean) proves that representatives for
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

[Method.of_perm](../../Rbs/Method.lean) proves that the union policy preserves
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

[Method.trust_first_iff](../../Rbs/Method.lean) proves a necessary and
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
[StaticCall.choose_iff](../../Rbs/StaticCall.lean) verifies the first covering
clause, and `literal_selection` connects singleton types with exact-value
selection. `accepted_iff` checks all permitted results of the selected
clause. A rejected result is a model witness, with no claim the
implementation will return it.

The command accepts the expression type and consumer requirement as
explicit inputs. The [local edit experiment](../../READER_DEMO.md#when-the-argument-moves-into-a-local)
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
both types accepts either form. The [edit test](../../READER_DEMO.md#an-explicit-sink)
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
difference from the type checks. The [CRuby test](../../test/method/origins.rb)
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

[Origins.positions_iff](../../Rbs/Origins.lean) proves that these positions
are exactly the ones that reproduce execution for every choice of
initial values, including shared references. Only straight-line local
copies precede the optional integer binding. The same origin check
supports [tuple forwarding](../../TUPLES.md). Mutating a referenced object
requires a separate analysis.

### Would inlining a saved receiver change the call?

```sh
bundle exec ruby script/nested_call.rb --edit test/method/nested/aliases.rb test/method/nested/inlined.rb test/method/nested/aliases.rbs
```

This compares the outer and inner receivers in Ruby evaluation order.
The example returns `changed` and exit code 1. Its witness changes
`[1,0]` to `[2,0]`. The outer call would use the third argument
instead of the second. The difference disappears on a run that passes
the same object twice. The [edit test](../../READER_DEMO.md#inlining-a-saved-receiver)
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
[OriginEdit.preserved_iff](../../Rbs/OriginEdit.lean) proves the universal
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

[The binding experiment](../../BINDINGS.md) compares the Ruby parameters
with RBS and replays two versions of the actual inline command.
[Lean](../../Rbs/Binding.lean) checks each bound value and whether it was
supplied or defaulted, even for explicit nil. The proof concerns two
concrete calls. Parsing, method bodies and return values remain outside
the proof.

## Can a replacement accept every previous positional and keyword call?

```sh
dir=test/method/binding
bundle exec ruby script/call_shape.rb Ticket#show "$dir/required_name.rbs" "$dir/ticket.rbs"
```

Pass the new declaration first. Making `name:` required breaks
`show("s")`. [Lean](../../Rbs/CallShape.lean) checks all admitted calls and
the result guarantees for one positional and one keyword parameter.
Omission and a supplied nil are distinct. The [experiment](../../BINDINGS.md#compare-all-admitted-calls-across-two-signatures)
includes eight replayed witnesses and two methods that share a
signature but return 220 and 200 for `payable(200, tax: 20)`.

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
[StaticEdit.preserves_iff](../../Rbs/StaticEdit.lean) proves that checking
against the original selected result suffices for every modeled consumer.
For either failure with a valid original, the theorem `StaticEdit.distinguishing_consumer` proves that an affected consumer exists. These are conditional static checks.
The experiment neither authorizes a rewrite nor proves behavior preservation.

---

[Japanese](README.ja.md)
