# Attribute visibility after sorting RBS

RBS 4.2.0's original `RBS::Sorter#sort_decl` can change whether a method
is public while preserving its owner, type and alias target. This
experiment runs the installed sorter unchanged. It is independent of
the [missing class alias bucket](SORTER_BUCKETS.md).

## A reader and its alias

```rbs
class Example
  private
  attr_reader f: Integer
  alias g f
end
```

After sorting and writing, the declaration reads

```rbs
class Example
  attr_reader f: Integer
  alias g f
end
```

RBS::DefinitionBuilder reports `f` and `g` as private before sorting and
public after reparsing. Both retain `() -> Integer`. The corresponding
private Ruby methods still reject `public_send`. Replacing the attribute
with an ordinary `def f: () -> Integer` keeps both methods private in
the sorted signature.

The [driver](script/sorter_visibility.rb) traces each stage.

| Stage | Observation for the private instance reader |
| --- | --- |
| Parsed declaration | A private marker precedes the reader with no inline modifier |
| Visibility pass | The copy in `visibility_annotated_members` has visibility `private` |
| Partitioning | The copy in `instance_attributes` has visibility `nil` |
| Emission | The same node appears without a preceding private marker |
| Reparse | Both methods resolve as public |

The attribute branches call `member.update(visibility: nil)`. The
ordinary method branches also remove inline visibility, but they
choose separate public and private buckets. The attribute branches
group by instance or singleton only. A method alias inherits the
visibility of its target in these examples.

## The reverse change

```rbs
class Example
  attr_reader f: Integer
  private def self.other: () -> void
end
```

The sorter emits the private singleton method before the instance
attribute. Without a public instance method it leaves the private marker
in effect for the attribute, so `f` becomes private. Adding a public
instance method causes a public marker to be emitted before the attribute.

A separate caveat concerns singleton attributes. A standalone private
marker followed by `attr_reader self.f: Integer` yields a public
singleton reader in DefinitionBuilder. The sorter temporarily labels
it private. An explicit `private attr_reader self.f: Integer` does
declare a private reader. Preserving every temporary annotation would
conflate these two cases.

## Reproduce the matrix

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/sorter_visibility.rb
bundle exec ruby script/sorter_visibility.rb --proof | cmp - test/SorterVisibility.lean
lake env lean test/SorterVisibility.lean
bundle exec ruby test/method/sorter_visibility.rb
```

The [regression](test/method/sorter_visibility.rb) covers 34 declarations
and 80 target or alias methods. It includes readers, writers and accessors
on instances and singleton classes, ordinary method controls, standalone
markers and inline overrides.

| Original accessibility | Sorted accessibility | Methods |
| --- | --- | ---: |
| private | public | 24 |
| public | private | 4 |
| private | private | 4 |
| public | public | 48 |

Every method kept its signature. Both environments must agree on owners
and alias links. The driver builds separate Ruby classes from the same
fixture choices and checks `respond_to?`, the original names, direct
invocation and `public_send` against the original accessibility. Sorting
the RBS alone does not change those Ruby classes.

## What the proof covers

[SorterVisibility](Rbs/SorterVisibility.lean) models the current marker,
explicit modifiers and the order of the relevant output sections.
An emitted attribute with no modifier is private exactly when it is an
instance attribute, the private singleton section is nonempty, and
the public instance method section is empty. `preserved_iff` characterizes
when that result agrees with the initial target and its aliases.
The ordinary method control is limited to the isolated instance method
cases.

The [generated replay](test/SorterVisibility.lean) checks all 34 observed
input, temporary and output visibility combinations. It relies on the
Ruby extractor, the modeled marker rules, the measured order of the
sections and the assumption that aliases follow their target. The
proof does not verify DefinitionBuilder, the Ruby interpreter or the
full sorting algorithm. The counts describe the chosen fixtures.

## Comparing two local edits

Both candidates remove `.update(visibility: nil)` when adding attributes
to the singleton and instance buckets. The first candidate, `retain`,
keeps the annotation pass unchanged. The second, `corrected`, also
defaults a singleton attribute with no inline modifier to public. It
leaves ordinary method handling unchanged. Neither changes the gem or
adds the previously missing alias bucket.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/visibility_edit.rb
bundle exec ruby script/visibility_edit.rb --source retain
bundle exec ruby script/visibility_edit.rb --source corrected
bundle exec ruby script/visibility_edit.rb --proof > /tmp/VisibilityEdit.lean
bundle exec ruby script/visibility_edit.rb --verify /tmp/VisibilityEdit.lean
```

### What changed in the 34 examples

For each version the [driver](script/visibility_edit.rb) sorts and
writes the same 34 declarations and reparses them. It compares each
result to the input signature. The 80 checked methods include aliases.
These counts include four ordinary method controls with their aliases.

| Version | Public kept | Private kept | Private became public | Public became private |
| --- | ---: | ---: | ---: | ---: |
| Original | 48 | 4 | 24 | 4 |
| Retain both annotations | 44 | 28 | 0 | 8 |
| Also correct singleton defaults | 52 | 28 | 0 | 0 |

The eight regressions in the middle row were public in the original
output. They come from standalone private markers before singleton
attributes on three classes. One reader and its alias, one writer
and its alias, and both accessor methods with both aliases account for
the eight changes. The corrected version preserves all 80 decisions.
DefinitionBuilder also confirms unchanged method types, owners and
alias targets. The separate CRuby fixtures check the input visibility.

### What holds beyond the examples

[SorterVisibility](Rbs/SorterVisibility.lean) models three independent
switches. One controls the fallback visibility of singleton attributes.
The others retain or erase the annotation on each of the two attribute
buckets. `compatible_iff` proves that among these eight combinations,
only the corrected policy preserves access for every input marker
sequence, explicit modifier and output marker sequence. The proof uses
three distinguishing cases. `retain_iff` pinpoints the loss from
retention alone. `aliases_preserved` applies the corrected rule to
unchanged payloads whose aliases inherit target visibility.

The [Lean replay](test/VisibilityEdit.lean) records source hashes, the
three selected fragments and flags, both general verdicts and 60
observations from the 30 attribute declarations under the two edits.
The remaining four ordinary method controls are checked in Ruby. The
[regression](test/method/visibility_edit.rb) matches every source byte to
one of the eight permitted programs before extracting a candidate. It
rejects an unrelated edit and a change to the proposed default. Verification
regenerates the Lean file, rejects mismatched bytes and passes only the
regenerated source to Lean.

The Ruby mapping of the edited code to switches, parsing, hashes and
runtime observations are trusted. The theorem concerns access decisions
under those rules. Preservation of concrete signatures and alias links
is a test result. An explicit public modifier may still change written
bytes even when visibility agrees.

## Emitting only necessary modifiers

The corrected candidate makes every attribute's visibility explicit.
A smaller edit to the output can omit a modifier if the declaration
already has the intended visibility at its new position.

* For a singleton attribute, the default in the model is public.
* For an instance attribute, use the last visibility marker before
  that output position, starting at public.

The [local candidate](script/minimal_visibility.rb) carries the corrected
value through the buckets and makes this choice while emitting each
attribute. It reads `current_visibility` immediately before the instance
attribute section. An unconditional public default would get the private
singleton section example wrong.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/minimal_visibility.rb
bundle exec ruby script/minimal_visibility.rb --source
bundle exec ruby script/minimal_visibility.rb --proof | cmp - test/MinimalVisibility.lean
lake env lean test/MinimalVisibility.lean
bundle exec ruby test/method/minimal_visibility.rb
```

In [SorterVisibility](Rbs/SorterVisibility.lean), `modifier_iff` gives
the exact condition for an explicit or absent modifier to represent
the desired access. `minimal_iff` proves uniqueness when the modifier
must also be absent whenever omission is correct. `minimal_aliases`
applies this rule to the target and its aliases under the previous
assumptions. Minimality concerns the presence of a modifier at one
site. There is no claim of a globally shortest file.

The [Lean replay](test/MinimalVisibility.lean) checks the output decisions
for the 30 attribute examples. Of these, 18 omit a redundant modifier,
nine keep private and three keep public. All 80 access decisions in the
34 fixtures agree with the input, including the ordinary method controls.

### The installed signature corpus

The [test](test/method/minimal_visibility.rb) compares the original sorter
and the two corrected policies independently on 92 RBS 4.2.0 signature
files. The two known class alias failures remain present in all versions.
The byte counts compare each candidate with the original sorter's output
on the other 90 files.

| Policy | Files with changed output | Attribute methods with changed accessibility relative to the input |
| --- | ---: | ---: |
| Original sorter | 0 | 3 |
| Always explicit | 67 | 0 |
| Omit redundant modifiers | 1 | 0 |

Only `sig/resolver/type_name_resolver.rbs` differs under the last policy.
The input declares `all_names`, `aliases` and `cache` on
`RBS::Resolver::TypeNameResolver` as private. The original sorter makes
them public. Both corrected candidates preserve the private declarations.
All three readers can be called with `public_send` on the installed Ruby
implementation. Preserving a signature's access policy and describing
the implementation's actual callability are different questions.

The byte comparison uses the raw written signatures. There are two
important qualifications to the separate DefinitionBuilder comparison.

* The two files that failed to sort stay unchanged. The four environments
  (input plus three outputs) include 542 attribute methods from successful
  files and 83 from those unchanged files. The test compares method names,
  owners, types and visibility for all 625.
* The original sorter passes only the declarations to the writer.
  This discards `use` directives in `ast/ruby/comment_block.rbs`,
  `inline_parser/comment_association.rbs` and `inline_parser.rbs`.
  Without imports, building definitions can fail on
  `Declarations::ClassDecl::SuperClass`. The type comparison restores
  the original imports in each temporary environment. This is a
  condition of the comparison, outside the visibility proof.
