# A recovered reader at a refactoring boundary

Can a Rails enum reader safely feed a method expecting a String? Does
splitting a local in that method preserve what happens? These are two
different questions. This experiment joins two independent
shop fixtures at a proposed call. It does not infer a call site.

## Run it

Use trusted checkouts. The experiment runs code from both repositories.
CI uses [railscan at 052edb2](https://github.com/meganemura/railscan/tree/052edb22afb394ef2073aa7fc749bb77bf9038f2)
and [tydy at 5524f01](https://github.com/meganemura/tydy/tree/5524f0106e21cb8cdc5a69f13b146d06d02af4a0).
The original run used [railscan at 60d76ce](https://github.com/meganemura/railscan/tree/60d76ce3c7640302142fbda8937c969bf77b7019)
and [tydy at 015d9d3](https://github.com/meganemura/tydy/tree/015d9d32926fc01b92bb246d5463f25cc9804dbd).

The two Railscan snapshots use facts formats 17 and 10 respectively.
The consumed attribute and enum fields are the same. The newer writer
also accepts an optional `touch:` keyword. No intermediate format is
assumed compatible.

From this repository, with the other two in adjacent directories, run
the following with Ruby 3.4 and the Lean toolchains installed.

```sh
lake build
BUNDLE_GEMFILE=test/observations/Gemfile bundle install
(cd ../tydy && bundle install)
(cd ../tydy/verification/lean && lake build)
ruby script/reader_split_demo.rb ../railscan ../tydy
```

For the pinned Tydy snapshot listed above, run the Lean build in
`../tydy/verification/rename`.

Each child process uses its own bundle. Launch the driver with plain
Ruby. It compares the saved facts, the generated Order interface and
the type of the argument to ProductCode#describe. It runs the real
split-local command in a temporary directory, replays the generated
proof and checks the method name and file digests. Both checks must
use the same consumer signature.

* Order#status admits three labels, all strings. Its two descriptions
  agree, and the declared consumer accepts the entire domain.
* Order#note also admits nil. Its two descriptions agree, but nil is
  a counterexample to compatibility with the same consumer.

## Challenge the premise with Rails

```sh
(cd ../railscan/test/fixture/shop && bundle install)
ruby script/reader_split_demo.rb --live ../railscan ../tydy
```

This boots a temporary copy of the Rails fixture with an in-memory
SQLite database. It collects fresh facts with Railscan::Reflect and
compares them with the checked-in reader. The test rolls back its
writes. The observation checker compares every read with the facts,
the generated signature and the actual consumer parameter. All three
reject each nil. The static verdict stays compatible. Both versions of the trusted consumer run on every observation.

| Observation | Order#status | Before and after the split |
| --- | --- | --- |
| Reload after saving a paid order | "paid" | "paid" |
| Order.new(status: nil) | nil | NoMethodError on split |
| Assign nil on a persisted order | nil | NoMethodError on split |
| Bypass assignment with update_columns and reload | nil | NoMethodError on split |

The last case is especially useful. The column is NOT NULL.
`order.update_columns("status" => "unmapped")` writes a non-null string
that has no label in the model's enum. After reload, `persisted?` is
true and `changed?` is false. `status_before_type_cast` still reports
"unmapped", while the reader returns nil. A constraint on the stored
labels or evidence about all writers would help justify this premise.

## An unchecked writer can violate the reader contract

The [six-line probe](test/enum/probe.rb) uses a string key. Rails
8.1.4.1 raises `NoMethodError` at `order.status.upcase` even before
reload. The live experiment checks the receiver and method of this
exception, then reads the row back and checks the stored label.

The generated `update_columns` has two overloads. The keyword form
restricts `status` to known labels and symbols. The second accepts
`Hash[String, untyped]`. Check the two actual method signatures
against the [isolated fixture](test/enum/probe.rbs) and run both
static checkers with a negative control.

```sh
BUNDLE_GEMFILE=test/observations/Gemfile bundle exec ruby test/enum/check.rb \
  ../railscan
```

Passing a checkout executes its signature generator. The saved tree
includes mixins from the full Rails signature collection, which are
missing from the standalone stub. Rebuild the shop signatures from
saved facts against the unit-test stub, then require the reader and
both writer overloads to match the saved declarations in order. With no
argument, the script uses the smaller isolated signature in this
repository. Steep 2.1.0 and Scarp 0.1.0 accept the probe in both cases. Changing only the argument
to `status: "unmapped"` produces a diagnostic on the update in both.
The fixture retains both overloads and the reader, with empty declarations
for unrelated nominal types. This demonstrates a precision gap in the
generated contract. Neither static checker has to reject an arbitrary
string value passed through `untyped`.

The two read descriptions agree even in the presence of this counterexample.
The refactoring preserves an existing failure. The Lean guarantees
apply to decoded domains and to the extracted method with shared
call semantics. Reflection, data collection, source extraction and
the link between these two examples remain outside the proofs.

## Repeat the integration check

The [Verify workflow](.github/workflows/verify.yml) runs a separate
`shop` job against the pinned pair above. This keeps a change
in a dependency from silently changing the example. When updating a
revision, inspect the generated signatures and rerun the keyword
control as well as the live case. With all three bundles installed,
run the same checks locally from this directory.

```sh
sh script/check_shop.sh ../railscan ../tydy
```

The job compares the stored signatures with fresh facts. Static checks
use the regenerated shop tree and the Rails test stub. Only the live
run boots Rails.

## Check coverage across the shop

The job also compares each of the 39 persisted attributes in six
models with the same `String` parameter. The [expected results](test/reader/shop.json)
record a fit, a counterexample, or the reason for missing evidence.
Both snapshots agree on 19 supported readers. Five fit the parameter.
Six can return nil and eight admit the integer 0. The remaining 20
readers have unsupported nominal types or lack a recovered read type.
This is a comparison against a hypothetical consumer for each reader.

Use `test/reader/coverage.rb SHOP_ROOT` under the observation bundle for
the full report. Add `--check` before the root to reproduce CI. In a
temporary copy, swapping nullability between `Customer#name` and
`Customer#email` in both the facts and generated RBS kept every count
unchanged. The check identified both readers individually.

## When the argument moves into a local

The same job runs [a separate overload experiment](test/method/local_edits.rb)
with the two overlapping declarations from [the checker comparison](test/method/overlap.rb).
It invokes the actual refactoring CLI on a temporary client.

```rbs
class Choice
  def pick: (1) -> String | (Integer) -> Integer
end
```

For the literal `choice.pick(1)`, Steep selects `String`. After extracting
`key = 1`, the argument in `choice.pick(key)` has type `Integer`, and
Steep selects `Integer`. The method and its declarations have not changed.

| Client | Edit | Result |
| --- | --- | --- |
| Calls `upcase` after `pick(1)` | Extract the argument | The new Integer result lacks `upcase`. The CLI restores the file. |
| Calls `bit_length` after `pick(key)` | Inline the local | The new String result lacks `bit_length`. The CLI restores the file. |
| Returns `String \| Integer` without another call | Either edit | The CLI writes the proposed source. |

Before invoking the CLI, [the fixture adapter](test/method/choice_input.rb)
obtains argument evidence independently of the target declaration.

* For the literal, Prism supplies the integer from the syntax.
* For the local, the adapter retains the source prefix through
  `key = 1` and replaces the call and its suffix with `nil`. A temporary
  signature declares Choice without a pick method and leaves the
  enclosing result untyped. Tydy::SteepCalls reads the local environment
  just before that nil expression. It reports `::Integer`.

Only the two simple client shapes are supported. Extra calls, rebinding
and stale source hashes fail the test. The consumer requirement remains
explicit. The constrained examples use String for the receiver of
`upcase` or Integer for `bit_length`. The other two use the declared
union return type.

For each original and proposed call, [the adapter](script/static_call.rb)
parses the same RBS file the refactoring CLI will see. Its SHA-256 must
match the fixture bytes. The test verifies the selected index, compares
the proposed call's verdict with the actual write or rollback, and
checks the RBS file is unchanged.

### Why inspect the local in isolation?

The experiment fixes each Ruby source and varies only the declaration.
It predicts from the independent input before inspecting the actual
argument and call nodes with Tydy::SteepCalls. It logs both digests,
zero-based half-open character spans and the two observed types.

| Expression | Input to Lean | Order | Observed argument | Observed call |
| --- | --- | --- | --- | --- |
| `pick(1)` | 1 | literal first | 1 | String |
| `pick(1)` | 1 | Integer first | Integer | Integer |
| `pick(key)` | Integer | either | Integer | Integer |
| `pick(key)` | Integer | disjoint 1 and 2 | Integer | untyped |

Using the observed argument as a prediction input would risk reusing
information from the selection under test. In the disjoint case neither
literal clause accepts the whole Integer type. Both orders yielded an
unresolved call for the local. The `untyped` observation is recorded
separately from the Lean verdict of no matching overload.

For each of the four edits, the probe executes the original and proposed
client twice, with the same two stub answers. All eight outcomes match,
including the pre-existing exceptions. The local changes the static
evidence available to the checker. These observations do not certify
arbitrary Ruby executions or infer the static type of an expression in Lean.

### The actual client and all possible clients

The same four cases now run a second check using only the two argument
types and the method signature. Extracting the literal changes the
selected result from String to Integer. The value 0 distinguishes a
client expecting the old result. Inlining the local permits a String
where an Integer was promised, with "s" as a witness.

This universal check fails in both directions, including the two
cases where the actual client accepts the union and the edit is written.
The distinction is deliberate. A possible client can break even when
this particular client stays within its declared result type.

### An explicit sink

The [nested edit test](test/method/nested_edits.rb) checks
`sink.accept(choice.pick(1))` and the variant using `key = 1`.
For each proposed edit it invokes the adapter on the original and
proposed files before running the editing command. It verifies both
source digests and the unchanged RBS digest. Each prediction takes
its receiver types from the parameter positions in `Client#consume`.
The selected overload and downstream diagnostic are never inputs.

| Parameter of Sink#accept | Extract 1 into key | Inline key as 1 |
| --- | --- | --- |
| String | Rolled back | Original fails |
| Integer | Original fails | Rolled back |
| String or Integer | Written | Written |

The observation suite checks all six starting calls with Steep and
Scarp. Only the four accepted starting calls enter the edit test.
Each rollback records one new argument mismatch and one new error
call. The test verifies the final bytes against the expected version.
These predictions cover the static argument check in this fixture.
They do not establish that arbitrary edits preserve runtime effects.

### Inlining a saved receiver

The [same integration test](test/method/nested_edits.rb) now issues four
more `inline-local` requests. The local `saved` holds the original
`sink`. Inlining replaces `saved.accept(...)` with `sink.accept(...)`.
The model compares the ordered receiver reads in the original and
proposed sources, even if the CLI later refuses the edit.

| Between the copy and the call | New call typechecks | Same receivers for all inputs | CLI |
| --- | --- | --- | --- |
| Nothing | Yes | Yes | Written |
| `sink = other`, same sink type | Yes | No | Refused |
| `sink = other`, different sink types | No | No | Refused |
| `sink = sink` | Yes | Yes | Refused |

The three refusals happened before rewriting. Each reported intervening
code. This is a conservative guard in the last case. In the two middle
cases giving each argument a distinct object exposes the change. With
the same sink type, passing one object twice makes the two programs
agree on that input. The tests run only these fixed clients in CRuby.
