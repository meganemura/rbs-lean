# A recovered reader at a refactoring boundary

Can a Rails enum reader safely feed a method expecting a String? Does
splitting a local in that method preserve what happens? These are two
different questions. This optional experiment joins two independent
shop fixtures at a proposed call. It does not infer a call site.

## Run it

Use trusted checkouts. The experiment runs code from both repositories.
It was exercised with [railscan at 60d76ce](https://github.com/meganemura/railscan/tree/60d76ce3c7640302142fbda8937c969bf77b7019)
and [tydy at 26629e9](https://github.com/meganemura/tydy/tree/26629e937b210056342d33823e4418a3b77b7867).
From this repository, with the other two in adjacent directories, run
the following with Ruby 3.4 and the Lean toolchains installed.

```sh
lake build
BUNDLE_GEMFILE=test/observations/Gemfile bundle install
(cd ../tydy && bundle install)
(cd ../tydy/verification/rename && lake build)
ruby script/reader_split_demo.rb ../railscan ../tydy
```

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
`order.update_columns(status: "unmapped")` writes a non-null string
that has no label in the model's enum. After reload, `persisted?` is
true and `changed?` is false. `status_before_type_cast` still reports
"unmapped", while the reader returns nil. A constraint on the stored
labels or evidence about all writers would help justify this premise.

The generated signature for `update_columns` itself restricts status
to the known labels and their symbols. The deliberately invalid write
models data escaping that contract, such as a row from an older enum
definition. This experiment makes no claim that a well-typed writer can
introduce an unknown label.

The two read descriptions agree even in the presence of this counterexample.
The refactoring preserves an existing failure. The Lean guarantees
apply to decoded domains and to the extracted method with shared
call semantics. Reflection, data collection, source extraction and
the link between these two examples remain outside the proofs.
