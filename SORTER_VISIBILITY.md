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
