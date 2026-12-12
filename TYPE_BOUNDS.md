# References in type parameters

A method can refer to a class only through a type parameter. Consider
this signature after removing the declaration of `Lib::Gone`.

```rbs
module Lib
  class Other
  end
end

class Gone
end

class Kept
  def value: [X < Lib::Gone] () -> X?
end

class Caller
  def read: (Kept) -> Object?
end
```

The unrelated top-level `Gone` does not provide `Lib::Gone`. The
method body and a real call can both succeed.

```ruby
class Kept
  def value = nil
end
class Caller
  def read(input) = input.value
end
```

`Caller.new.read(Kept.new)` returns nil in CRuby. The class named in
the bound is still missing. On this example RBS 4.2.0 and 4.3.0 both
accepted `rbs validate`. Steep 2.1.0 and Scarp 0.1.0 reported no
diagnostic in the 4.2.0 bundle. This is the same upper-bound example
used to check class edits in the refactoring experiment.

## Which references are visible?

[The experiment](script/type_bounds.rb) compares six reference sites,
the spellings `Lib::Gone` and `::Lib::Gone`, and presence or absence of
the declaration. Each bundle checks 24 signatures. The controls use
the same caller, passing `Kept[untyped]` for required class parameters
and `Kept` when the class declares a default. Both versions reject the
additional method default syntax `[X = Lib::Gone]` at the equals sign.
Those parse failures are outside the 24 signatures.

* `MethodType#each_type` yields only `X?` in every parameter case. It
  sees `Lib::Gone?` in the direct return control.
* `MethodType#map_type_bound` visits the method upper and lower bounds.
  Class parameters belong to the enclosing declaration.
* Visiting each method and class parameter with `TypeParam#map_type`
  recovered all five parameter cases. The test also reads
  `upper_bound_type`, `lower_bound_type` and `default_type` directly.
* Before deletion, both spellings resolve to `::Lib::Gone`. Afterwards
  the relative spelling remains relative and the absolute spelling
  remains absolute. The probe checks the absolute class key in
  `env.class_decls` independently. The spelling alone cannot prove
  existence.

Both versions of DefinitionBuilder still build `Kept#value` for all
parameter cases after deletion. With a direct missing return type,
4.2.0 raises `NoTypeFoundError` and 4.3.0 still builds the method.

## Diagnostics after deletion

All original files passed. Both spellings gave the same results.
Each diagnostic column below records what the tool **reported**.
The referenced class was absent in every row.

| Location of the removed name | rbs validate, both versions | Steep | Scarp |
| --- | --- | --- | --- |
| Method upper bound | None | None | None |
| Method lower bound | None | None | None |
| Class upper bound | Missing type | Unknown type | Unknown type |
| Class lower bound | Missing type | None | None |
| Class default | Missing type | Unknown type | Unknown type and caller body mismatch |
| Direct return | Missing type | Unknown type twice | Unknown type twice |

The [test](test/method/type_bounds.rb) checks file, line and diagnostic
code for the type checkers. Both checkers run with RBS 4.2.0. Only the
Scarp class-default case generated a Ruby-side diagnostic. No runtime
error follows from that observation for the nil example.

## Proof boundary

[TypeBounds.sufficient_iff](Rbs/TypeBounds.lean) characterizes when
checking a projected list suffices to establish existence of a required
list for **every** inventory. The scan must include every required key.
For necessity one can take the scan itself as the inventory. The
`omitted_iff` theorem characterizes a missing parameter reference after
the ordinary check succeeds.

[The examples](test/TypeBounds.lean) distinguish coverage of paths from
coverage of individual source sites. If a path occurs in a return type
and a bound, one occurrence can suffice for existence. A rewrite may
still need both locations. The Ruby test generates kernel-checked Lean
examples for all 24 projections. It expects one known reference in
each input and compares the scan with and without the parameter roots.

The generated signatures use only direct class names, no imports, a
single root `Lib` and no competing nested `Lib`. These assumptions let
the probe compare both spellings as one path. The syntax, extraction,
name resolution and correspondence with Ruby diagnostics are observed
outside Lean. Nested types inside a bound require further traversal.
These tests do not establish type parameter inference or subtyping.

## Replay

Run from the repository root with the observation bundle installed.
The second bundle uses the pinned refactoring checkout at `TYDY`.

```sh
lake build Rbs.TypeBounds
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby test/method/type_bounds.rb
BUNDLE_GEMFILE="$TYDY/Gemfile" bundle exec ruby test/method/type_bounds.rb --rbs-only
```

With either bundle, `bundle exec ruby script/type_bounds.rb` prints
the per-file projections and results. Add `--lean` to print the closed
examples for replay.

## Nested occurrences in a bound

A parameter root may itself be a name, contain several names, or contain
none. The [recursive probe](script/bound_tree.rb) checks eight upper
bounds in `[X < …] () -> X?` against RBS 4.2.0 and 4.3.0. Each form
is parsed with a preceding emoji so that byte offsets and character
offsets differ. A fixture builder records the character range of each
named fragment before RBS sees the text.

| Upper bound | `upper_bound` returns a type | Named root | Occurrences of `Lib::Gone` |
| --- | --- | --- | ---: |
| `Lib::Gone` | Yes | Lib::Gone | 1 |
| `Lib::Gone?` | No | — | 1 |
| `(String \| Lib::Gone)` | No | — | 1 |
| `Array[Lib::Gone]` | Yes | Array | 1 |
| `Hash[Lib::Gone, Array[Lib::Gone?]]` | Yes | Hash | 2 |
| `[Lib::Gone, Lib::Gone?]` | No | — | 2 |
| `{ one: Lib::Gone, two: ^(Lib::Gone) -> Lib::Gone }` | No | — | 3 |
| `^(Lib::Gone, String) [self: Lib::Gone] -> Lib::Gone` | No | — | 3 |

`upper_bound_type` and `MethodType#map_type_bound` supplied the same
root object in every case. Looking for the target name only at the
root found one of fourteen occurrences. Visiting the current node
and recursively visiting its `each_type` children found all fourteen.
With the declaration present each resolved to `::Lib::Gone`. Removing
the declaration left every occurrence at the same site with its
unresolved relative spelling.

In the Proc case, traversal visits the arguments, return type and
then the self binding. Source order puts self before the return.
A site in one fixture consists of its name and the start and
exclusive end of `location[:name]` in characters. For applications
this range excludes the type arguments. Replacing the self site
with a duplicate of the first argument keeps even the count of each
name the same. Comparing the complete sites rejects the replacement.

Four controls come from the installed RBS core. `Array.try_convert`
has an `Array[U]` bound and two `Array#[]=` overloads have
`_ToAry[E]` bounds. The roots name a class or interface. The children
`U` and `E` are type variables. The default for `R` in
`RBS::Ops::_Compare` is `(-1 | 0 | 1)?`, with three literals and no
named sites. These controls check the distinction between variable,
literal and named nodes.

[BoundTree.exactSites_iff](Rbs/BoundTree.lean) proves that walking
the supplied forest gives a permutation of the required sites exactly
when every site's multiplicity matches. `sufficient` transfers this
to the earlier existence check after projecting each site to a path.
The [test](test/method/bound_tree.rb) regenerates Lean examples from the
twelve trees and checks two negative controls. RBS parsing, construction
of the trees and expected spans, and real name lookup are outside the
proof. Each comparison concerns one source snapshot. Edits that move
positions require a separate correspondence between old and new sites.

```sh
lake build Rbs.BoundTree
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby test/method/bound_tree.rb
BUNDLE_GEMFILE="$TYDY/Gemfile" bundle exec ruby test/method/bound_tree.rb
```

With either bundle, run `bundle exec ruby script/bound_tree.rb` for
the observed trees and spans, or add `--lean` to print the examples.
