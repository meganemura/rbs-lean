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
