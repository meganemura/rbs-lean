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
