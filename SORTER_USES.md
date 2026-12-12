# Type names after sorting

An unqualified name can stay in the signature and acquire a different
meaning. In RBS 4.2.0 the bundled `ast/ruby/comment_block.rbs` uses
`use Prism::Comment`. After `RBS::Sorter#run` the signature still says
`Array[Comment]`. The resolved element type changed from
`::Prism::Comment` to `::RBS::AST::Comment`.

The following smaller example has the same failure. Remove the top-level
`Thing` to get a missing name instead.

```rbs
use Lib::Thing

module Lib
  class Thing
  end
end

class Thing
end

class Probe
  def read: () -> Thing
end
```

The original `#run` discards the second value from
`Parser.parse_signature` and passes only the sorted declarations to the
writer. [The experiment](script/sorter_uses.rb) changes two lines in a
temporary subclass to capture the directives and pass
`directives + sigs` to the writer. It makes no other edits to the
installed sorter. Both versions run only on fresh temporary files.
TracePoint checks which directive objects reach the writer, including
their order. A second parse checks which bindings survive serialization.
An independent environment for each output resolves the method types
with `RBS::DefinitionBuilder`.

## Observed results

Five small inputs exercise a missing name, a competing top-level name,
a renamed import (`as Item`), a redundant import and no import. The
first three failed or changed meaning with the original sorter. All five
preserved the selected method type with forwarding.

Of 92 bundled signature files, 90 sorted in both versions. Two files
with class aliases failed in both and were left at their input bytes in
both environments. The 87 successful files without directives had
identical output across the two sorters. The other three changed. These
are the three method types inspected, using the raw output without
manually restoring imports.

| Method | Input and experiment | Installed sorter |
| --- | --- | --- |
| `RBS::AST::Ruby::CommentBlock#initialize` | `Array[::Prism::Comment]` | `Array[::RBS::AST::Comment]` |
| `RBS::InlineParser::CommentAssociation#blocks` | `Array[::RBS::AST::Ruby::CommentBlock]` | Missing `CommentBlock` |
| `RBS::InlineParser::Parser#parse_super_class` | `::RBS::AST::Ruby::Declarations::ClassDecl::SuperClass?` | Missing `Declarations::ClassDecl::SuperClass` |

The table shows the affected part of each type. The [regression
test](test/method/sorter_uses.rb) checks complete types for successful
resolutions and the missing names for failures. The independent
[visibility](SORTER_VISIBILITY.md) and class alias issues remain.

## Checked scope

[SorterUses.reference_iff](Rbs/SorterUses.lean) considers explicit
imports with distinct local names. A relative name uses the imported
head or a fixed partial lookup, then appends the same suffix. For any
list of sorted declarations, resolution is preserved precisely when
the writer receives the imports, the head has no import, or the
fallback gives the same path. The `missing` and `rebound` theorems
distinguish two failures. [Examples](test/SorterUses.lean) exercise a
nested suffix and the competing `Comment` paths.

The model assumes a fixed lookup environment and successful resolution
of any appended suffix. The Ruby adapter rejects wildcard clauses,
duplicate local names and other directives. The proof assumes the
translation of the two writer inputs into the model. The parser, writer,
declaration lookup, type existence and application of the edit in Ruby
are tested or trusted. This experiment makes no general claim about
sorting preserving all signature semantics.

## Replay

Use the observation bundle from the repository root. The last command
prints the candidate source without installing it.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/sorter_uses.rb
bundle exec ruby test/method/sorter_uses.rb
bundle exec ruby script/sorter_uses.rb --source
lake build Rbs.SorterUses
lake env lean -DwarningAsError=true test/SorterUses.lean
```

## When the directives stay unchanged

Consider a class deletion with this signature. The referenced name is
the head of the optional return type in `Kept#value`.

```rbs
use Lib::*

module Lib
  class Other
  end
  class Gone
  end
end

class Gone
end

class Kept
  def value: () -> Gone?
end
```

Delete only `Lib::Gone`. The same text `Gone?` now resolves to
`::Gone?` because the wildcard has one fewer child. A tool comparing
only the directives or the unqualified return type can miss this edit.

[The probe](script/use_map.rb) builds fresh environments for five
directive lists, each with both children, only `Other`, and no children.
The following table shows the effective head. Here `alias` abbreviates
`use Lib::Other as Gone` and `*` denotes `use Lib::*`. The last matching
clause wins. A dagger marks a selected path with no class declaration.

| Directives in order | Both children | Only Other | No children, 4.2.0 | No children, 4.3.0 |
| --- | --- | --- | --- | --- |
| `*` | `::Lib::Gone` | `::Gone` | KeyError | `::Gone` |
| alias, `*` | `::Lib::Gone` | `::Lib::Other` | KeyError | `::Lib::Other` † |
| `*`, alias | `::Lib::Other` | `::Lib::Other` | KeyError | `::Lib::Other` † |
| `use Lib::Gone` | `::Lib::Gone` | `::Lib::Gone` † | `::Lib::Gone` † | `::Lib::Gone` † |
| none | `::Gone` | `::Gone` | `::Gone` | `::Gone` |

RBS 4.2.0 raises `KeyError` when expanding a wildcard with no direct
children. RBS 4.3.0 skips the empty expansion. For the explicit
`use Lib::Gone` example with the class removed, building the instance
definition raises `RBS::NoTypeFoundError` on 4.2.0. On 4.3.0 it returns
`() -> ::Lib::Gone?` even though the class is absent. This observation
concerns `DefinitionBuilder#build_instance` alone. The separate
`rbs validate` command checks the referenced type.

Per version, three of ten edits preserve this reference. Removing
`Lib::Gone` while keeping `Lib::Other` works with the alias last.
Without imports, both deletions preserve the global reference.

### What Lean checks

[UseMap.last_match](Rbs/UseMap.lean) proves that forward updates give
the last applicable binding or the ordinary fallback. The input to
[UseMap.acceptable_iff](Rbs/UseMap.lean) is a pair of snapshots for
one relative head with a common suffix. Each snapshot records ordered
groups of bindings, a possible fallback for that head, the known paths
and the policy for an empty group. A singleton group represents an
explicit import and a group of direct children represents a wildcard.
Names within one group are unique. The executable check accepts exactly
when both maps build, the selected heads agree, and the full path exists
on both sides. It also rejects two identical missing targets.

[The test](test/method/use_map.rb) compares the real `UseMap` lookup,
fallback, declaration inventory and method type against the expected
table. It generates closed Lean examples using the observed bindings and
checks them in the kernel. Marking a deleted target as present while
leaving the inventory unchanged must make Lean reject the examples.
[Additional cases](test/UseMap.lean) cover a missing nested suffix.

The proof takes wildcard expansion, fallback, inventory, the empty
group policy and their extraction as inputs. The experiment restricts
the return type to `Gone?` and the inventory to the three possible class
paths. It does not establish class identity across renames, check unused
directives, compare class bodies or certify all references in a file.

### Run both versions

The observation bundle checks 4.2.0. The shop job uses the pinned
refactoring checkout's bundle for 4.3.0. From the repository root, with
both bundles installed and `TYDY` set to that checkout, run

```sh
lake build Rbs.UseMap
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby test/method/use_map.rb
BUNDLE_GEMFILE="$TYDY/Gemfile" bundle exec ruby test/method/use_map.rb
```

With either bundle, `bundle exec ruby script/use_map.rb` prints the
observed snapshots and `--lean` prints the generated Lean examples.

## What validation detects

[The validation probe](script/validate_use.rb) runs the installed
`rbs -I . validate` executable in a fresh directory for every input.
It uses the five directive lists above and three more. Each of the
eight inputs starts with both child classes. Each is edited in two
ways, deleting only `Lib::Gone` or deleting both children.

* **Unused** adds `use Lib::Gone as Saved` to the plain file. The method
  still names the global `Gone`. No method uses `Saved`.
* **Shadowed** uses `use Lib::Gone` followed by
  `use Lib::Other as Gone`. The second binding wins. Deleting only
  `Lib::Gone` leaves the method type pointing to `::Lib::Other?`.
  Checking only the final import map would miss the first clause.
* **Combined** uses `use Lib::Gone as Saved` and `use Lib::*`. Deleting
  only `Lib::Gone` changes the reference to `::Gone?` and leaves a
  dangling explicit import at the same time.

All eight baselines validated on both versions. The following rows
partition the sixteen edits per version. The last four rows all had
exit status zero. They record the result of independently comparing
the reference and checking the remaining explicit imports.

| Outcome | 4.2.0 | 4.3.0 |
| --- | ---: | ---: |
| Empty wildcard raised KeyError before validation | 4 | 0 |
| Referenced class missing, NoTypeFoundError | 3 | 5 |
| Existing target changed | 2 | 3 |
| Only a dangling explicit import | 3 | 3 |
| Both a changed target and a dangling import | 1 | 2 |
| Same declared target and all explicit imports intact | 3 | 3 |

Thus 9 and 11 edited files respectively passed validation. For example,
when the explicit `use Lib::Gone` still supplies the method's return
type, validation rejected the absent class on both versions. This
catches the case where 4.3.0 returned a method type from
`DefinitionBuilder` alone. A/B comparison addresses a different
question. The file with only a wildcard and a competing top-level
class is valid on both sides, even when the reference changes.

### Checks after validation

For one relative reference with a fixed suffix, suppose both snapshots
have a successfully resolved, declared target.
[UseMap.checked_iff](Rbs/UseMap.lean) proves that comparing the selected
heads suffices and is necessary for reference preservation under that
assumption. Requiring all explicit imports in the edited file to name
declared targets is an additional policy.
`UseMap.dangling_iff` characterizes each reported violation and
`UseMap.afterChecks_iff` proves the conjunction for this policy.

[The regression test](test/method/validate_use.rb) separately checks
that success of this version's CLI coincides with an existing target
on these 24 inputs. It replays the incremental checks in Lean for
successful edits. The proof does not establish that a validator checks
every reference. A [counterexample](test/UseMap.lean) shows why the
precondition matters when neither side has a valid target. The test
uses the same fixed method and class inventory as the wildcard probe.
It does not inspect arbitrary signature edits or all callers.

Run the two probes from the same directories as above. With either
bundle, `bundle exec ruby script/validate_use.rb` prints individual
observations and `--lean` emits the examples.

```sh
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby test/method/validate_use.rb
BUNDLE_GEMFILE="$TYDY/Gemfile" bundle exec ruby test/method/validate_use.rb
```

## Following the result into a client

What happens to a client of `Kept#value` after removing `Lib::Gone`?
The [client experiment](script/use_client.rb) keeps the wildcard and
the sibling class. It adds a zero-argument `size` to each class and
checks this Ruby body against three return requirements.

```ruby
def read(input)
  input.value&.size
end
```

The receivers are nullable. `input` has type `Kept`, and `read` declares
`Integer?`. The two controls use the same body with
`(Integer | String)?` and `Integer`. The original `Lib::Gone#size` and
the alias control's `Lib::Other#size` return `Integer`.

| Setup | Resolved receiver before → after | Expression type before → after | New error on `read` |
| --- | --- | --- | --- |
| Wildcard, global size returns String | `::Lib::Gone?` → `::Gone?` | `Integer?` → `String?` | Yes |
| Wildcard, global size returns Integer | `::Lib::Gone?` → `::Gone?` | `Integer?` → `Integer?` | No |
| Alias after wildcard | `::Lib::Other?` → `::Lib::Other?` | `Integer?` → `Integer?` | No |

All six signatures passed `rbs validate` on 4.2.0. Steep 2.1.0 and
Scarp 0.1.0 matched the Lean decisions for all 18 bodies. The wider
control always passed. The non-nullable control always received
`Ruby::MethodBodyTypeMismatch`, including before the edit. Nil was
already possible. Only the first setup introduced a new diagnostic.

[The regression test](test/method/use_client.rb) runs the same `read`
body in CRuby with explicit providers of the selected class and with
nil. Editing a signature by itself does not change a runtime object.
The String provider returned `"seven"`, making a subsequent
`result&.bit_length` raise `NoMethodError`. An Integer provider can
return the same 7 as the original or a different 11. Both satisfy the
type requirement. Nil skipped both calls. These 13 observations check
particular providers and inputs.

[UseClient.check_iff](Rbs/UseClient.lean) requires a declared target,
a supplied method contract at that path, and a consumer accepting nil
and every scalar result allowed by that contract.
`UseClient.preserves_iff` reduces preservation of **all** previous
result requirements to one inclusion in the original nullable result.
The selected owners may differ. The [examples](test/UseClient.lean)
separate missing lookup evidence from widening a consumer.

The adapter reads resolved return types and owners with DefinitionBuilder
and predicts each diagnostic with the single-field inclusion checker.
Generated Lean examples check the predictions against the imported
paths and method tables. The proof assumes that the receiver can be
nil and that lookup and non-nil returns follow the supplied contracts.
It covers the normal return values of this one expression. The parser,
method lookup, provider choice, effects and exceptions are outside it.

```sh
lake build
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/use_client.rb
bundle exec ruby test/method/use_client.rb
```

Add `--lean` to the first Ruby command to print the generated examples.

## Imports in module self types

[The regression](test/method/use_self_type.rb) observes the argument
in `module Kept : _HasValue[Gone]`. With `use Lib::*`, deleting
`Lib::Gone` while keeping another child of `Lib` and the root
`::Gone` leaves both files valid under `rbs validate`. RBS 4.2.0
and 4.3.0 both resolve the original argument to `::Lib::Gone` and
the edited argument to `::Gone`. The source text of the self type
is identical. Both versions also resolve a direct self-type name
inside its own module, as shown by `::Lib::Kept::Gone`.

Five import layouts compare both endpoints and feed the observed
argument into the existing [UseMap](Rbs/UseMap.lean) replay. An
absolute argument and a later alias provide controls. The replay
requires the selected declaration to exist and the selected path
to stay the same. RBS supplies the module and its single resolved
type argument for these fixtures.
