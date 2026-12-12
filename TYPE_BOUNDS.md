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

## Renaming a variable at the root

When a parameter name changes, an occurrence should still select the
same parameter. A class parameter and a method parameter can share the
same spelling. This makes two outcomes of a stale name possible.

### An unbound variable when reopening a class

```rbs
class Pair[A, B < A]
end

class Pair[P, Q < P]
end
```

The second declaration uses fresh names and keeps the dependency on
the first parameter. In RBS 4.2.0 and 4.3.0, building the singleton
definition raises `RBS::GenericParameterMismatchError`. Calling
`RBS::AST::TypeParam.rename` directly on the first parameter list with
new names `P` and `Q` gives `[P, Q < A]`. No parameter named `A`
remains in that list. The same issue affects the direct lower bound
`B > A` and the default `B = A`.

### A captured variable in a generated constructor

```rbs
class Pair[A]
  def initialize: [A, B < A] (A, B) -> void
end
```

In the input, the method's `A` shadows the class's `A`. When building
`Pair.new`, RBS puts both parameter lists in one scope. A typical
generated signature is

```text
[A, A@1, B < A] (A@1, B) -> ::Pair[A]
```

The fresh name varies per process. The first argument uses the renamed
method parameter, and the return uses the class parameter as intended.
The bound on `B` still says `A`, which now selects the class parameter.
The same capture occurs for the lower bound. The regression test checks
the generated argument and return slots alongside the bound.

### Comparing substitutions

[The probe](script/bound_rename.rb) runs the installed implementation
and an experimental replacement in separate Ruby processes. The
installed `TypeParam.rename` uses `map_type` to apply substitution to
the children of each parameter type. A variable at the root has no
children. The experimental worker applies `sub` to each complete
parameter type using `TypeParam#map_type`. The replacement runs
in that Ruby worker process. The installed gem stays unchanged.

| Scope | Root `A` on the installed versions | `Array[A]` and `A?` on the installed versions | Experimental worker |
| --- | --- | --- | --- |
| Reopened class, upper and lower bounds and default | 3 mismatches | 6 accepted | 9 accepted |
| Generated `.new`, upper and lower bounds | 2 captures | 4 preserved | 6 preserved |

Both workers rejected a deliberately changed dependency. The first
declaration used `[A, C, B < A]`, the second `[P, R, Q < R]`. The bound
moved from the first slot to the second.

The [test](test/method/bound_rename.rb) separately reproduces an
existing workaround from Tydy's `rename-type-param` comparison. That
comparison assigns fresh positional names and applies
`method.map_type_bound { _1.sub(subst) }` before calling
`TypeParam.rename`. The six method-bound cases retained their original
slot using the installed gem. The test replays those Ruby operations
in isolation. Class reopening and constructor generation use the
separate worker comparison described above.

### What is proved

[BoundRename.check_iff](Rbs/BoundRename.lean) checks one variable
occurrence with a supplied scope in lookup order and a list of
enclosing constructors. The check succeeds exactly when the two
expressions produce the same defined result for every assignment to
class and method slots and every interpretation of those constructors.
Choosing the slot itself as the argument witnesses a changed binding.
An unbound variable fails even when both sides are unbound.
`renamed_iff` specializes this to a change of name under an unchanged
constructor context.

Each worker reports the printed name and selected slot separately.
Generated examples replay the slot checks in Lean. The Ruby adapter
supplies the scope and constructor context and pairs the corresponding
occurrences. It assumes the input method parameter shadows the class
parameter. The observed result is the binding in the signature for
these direct, Array and optional forms.

```sh
lake build Rbs.BoundRename
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby test/method/bound_rename.rb
BUNDLE_GEMFILE="$TYDY/Gemfile" bundle exec ruby test/method/bound_rename.rb
```

Use `bundle exec ruby script/bound_rename.rb` with either bundle for
the individual input and output signatures. Add `--lean` to print
the generated checks.
