# Which type does an inherited reader return?

In RBS 4.2.0, `RBS::Environment::SingleEntry` defines `name` and
`decl` using Ruby's `attr_reader`. Each of six empty subclasses
inherits both readers. The RBS declarations in `sig/environment.rbs`
assign their return types using two type parameters.

```rbs
class SingleEntry[N, D]
  attr_reader name: N
  attr_reader decl: D
end

class GlobalEntry < SingleEntry[Symbol, AST::Declarations::Global]
end
```

For `GlobalEntry#name` the owner is `SingleEntry`, the selected
parameter is `N` at position 0 and its actual type is `::Symbol`.
The same reader on `InterfaceEntry` returns `::RBS::TypeName`.

## Replay against the gem

Use the pinned observation bundle from the repository root.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/single_entry.rb
bundle exec ruby test/method/single_entry.rb
```

The [adapter](script/single_entry.rb) parses the installed
`lib/rbs/environment.rb` with Prism and takes the corresponding class
declarations from the resolved RBS environment. The report includes
SHA-256 hashes of both source files. For each direct subclass it sends
the declared reader variable, the ordered formal and actual parameters
and the owner and parent names to Lean. Only then does it use
`RBS::DefinitionBuilder` to compare instantiated types and owners.

The replay also compares each CRuby method owner and checks both
returned values on each loaded entry with `RBS::Test`.

| Receiver | Type of name | Declaration argument D | Entries observed |
| --- | --- | --- | ---: |
| ClassAliasEntry | TypeName | ClassAlias or ClassModuleAliasDecl | 6 |
| ConstantEntry | TypeName | Constant or ConstantDecl | 637 |
| GlobalEntry | Symbol | Global | 51 |
| InterfaceEntry | TypeName | Interface | 92 |
| ModuleAliasEntry | TypeName | ModuleAlias or ClassModuleAliasDecl | 1 |
| TypeAliasEntry | TypeName | TypeAlias | 170 |

Counts refer to this run with the pinned core and gem signatures. The
default inventory contained no module aliases. The driver adds one
temporary declaration, `module SingleEntryControl = RBS`, to exercise
that subclass. The report records this control. The test requires each
subclass to have an observation and does not fix the inventory counts.

## What Lean establishes

[GenericReader.instantiate_iff](Rbs/GenericReader.lean) proves that
a successful answer selects exactly the position declaring the reader's
variable and returns the actual argument at that position. The parent
must match the reader owner. `exists_iff` characterizes success by this
owner equality and a well-formed argument layout. `interpret` shows
that applying any interpretation to all actual arguments before selection
gives the same result as interpreting the selected argument afterwards.

The CLI uses opaque strings for resolved actual types, including the
three union arguments above. It does not parse those strings.

```sh
echo '{"id":"GlobalEntry#name","owner":"SingleEntry","parent":"SingleEntry","parameters":["N","D"],"result":"N","arguments":["::Symbol","::RBS::AST::Declarations::Global"]}' | .lake/build/bin/rbs-check --generic-reader
```

The response gives `index: 0` and `type: "::Symbol"`. Changing the
parent alone yields `failed: ["owner"]`. Duplicate formals, an unbound
variable or an arity mismatch give an input error.

## What the proof assumes

The theorem starts at a direct inheritance edge with an unmodified
reader. The Ruby driver checks the expected empty subclasses, and
the RBS resolver supplies the fully qualified class names and actual
arguments. Source extraction, name resolution, method dispatch, the
semantics of union members and the conformance of constructed objects
remain outside the proof.

The [negative controls](test/method/single_entry.rb) demonstrate two
ways a correct substitution can be applied to the wrong inputs.

* Selecting D for `GlobalEntry#name` preserves the owner and yields a
  Global declaration type. The observed symbol fails that type.
* Constructing a GlobalEntry with a string as its name succeeds in CRuby.
  Its reader returns that string, and the value fails the Symbol check.

## Reordering the two type parameters

Change `SingleEntry[N, D]` to `SingleEntry[D, N]`. Keep each reader's
variable fixed. The coordinated edit also exchanges the two actual
arguments in each subclass declaration. For example, GlobalEntry
changes from `SingleEntry[Symbol, AST::Declarations::Global]` to
`SingleEntry[AST::Declarations::Global, Symbol]`.

The [driver](script/reader_swap.rb) uses the gem's original RBS source
and declaration spans. It edits temporary copies and leaves the gem
unchanged. Give it a new directory to retain all eleven versions of
`environment.rbs`. Omit the argument for just the JSON report.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
out=$(mktemp -d)
bundle exec ruby script/reader_swap.rb "$out/files" > "$out/report.json"
diff -u "$out/files/original.rbs" "$out/files/original_coordinated.rbs"
diff -u "$out/files/original_coordinated.rbs" "$out/files/original_missed_GlobalEntry.rbs"
cmp "$out/files/equal_control_coordinated.rbs" "$out/files/equal_control_missed_GlobalEntry.rbs"
```

Both `diff` commands show intentional changes and return 1. The final
`cmp` succeeds. The report records hashes and the source position of
each actual argument in each generated edit.

For each version the driver loads the copied signatures and checks the
owner and return type of each of the twelve inherited readers against
RBS::DefinitionBuilder. Across the eleven versions this gives 132 checks.
The six individual omissions each affect exactly the two readers of
the skipped subclass. For example, skipping GlobalEntry makes `name`
return the declaration type and `decl` return Symbol in the signature.
The Ruby implementation has not changed.

### What the files alone establish

For these fixed two parameters and readers, the before and after
signatures determine the concrete result types. If the two actual
arguments differ, exchanging them and leaving them in place produce
distinguishable outputs. This assumes those are the two possible edits.
The files alone do not reveal the history of an arbitrary edit.

The separate equal-argument control starts with a synthetic version of
GlobalEntry using `SingleEntry[Symbol, Symbol]`. Its coordinated and
incomplete outputs have **identical bytes**, including the same SHA-256.
Both preserve the two concrete types. No comparison of those files
can tell which operation was performed. The generator records each
operation as it builds the replacement. The checker verifies that the
record is consistent with the types. For equal arguments, both records
are consistent, so a claim about the operation depends on trusting the
record.

| Generated edit | Concrete result types preserved | Works for every possible pair of arguments |
| --- | --- | --- |
| All six subclasses updated | Yes | Yes |
| One original subclass skipped | No | No |
| Equal-argument control, all updated | Yes | Yes |
| Equal-argument control, GlobalEntry skipped | Yes | No |

[ReaderSwap.preserves_iff](Rbs/ReaderSwap.lean) proves that keeping
both reader results is equivalent to the new arguments being the
reversal of the old pair. `concrete_iff` and `family_iff` allow a
skipped child precisely when its two arguments are equal.
`universal_iff` establishes the stronger condition for every possible
pair, using distinct Boolean values to expose a missed swap.

The `--reader-swap` JSON Lines mode takes an explicit operation.
Origins `[1,0]` select the second argument then the first. Origins
`[0,1]` leave both in place. The report's `changed` list comes from
the concrete type comparison and `not_universal` lists children whose
recorded operation fails the all-arguments property.

```json
{"id":"equal","owner":"SingleEntry","parameters":["N","D"],"reordered":["D","N"],"before":["Symbol","Symbol"],"after":["Symbol","Symbol"],"origins":[0,1]}
```

This returns `ok: true` and `universal: false`. Inconsistent origins
or a malformed layout give an input error. The proof is limited to
the two inherited reader substitutions under a common owner. It does
not establish compatibility of constructors, other generic uses or
arbitrary edits to the RBS files.
