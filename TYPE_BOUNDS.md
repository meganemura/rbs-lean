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

## Explicit type arguments at a constructor call

The [application probe](script/bound_call.rb) uses RBS 4.2.0,
Steep 2.1.0 and Scarp 0.1.0. Two initializers differ in the name of
their first method parameter. Two direct methods provide controls.

```rbs
class Pair[A]
  def initialize: [A, B < A] (A, B) -> void
end
class Other[A]
  def initialize: [P, B < P] (P, B) -> void
end
class Plain
  def self.make: [A, P, B < P] (P, B) -> Pair[A]
  def self.fixed: [A, P, B < String] (P, B) -> Pair[A]
end
```

The first type argument of each call specifies the class argument of
the result. The next two give the parameter types of the two value
arguments. For example, both of these calls supply an Integer followed
by a String.

```ruby
Pair.new(1, "b")  # $ String, Integer, String
Other.new(1, "b") # $ String, Integer, String
```

In both initializers the second value's type must fit the first
value's type. In this example `String` fails that requirement.
The generated `Pair.new` instead ties the bound to the class slot,
which here is `String`. This changes the modeled decision.

### Observed checks

The probe varies all three explicit type arguments over Integer and
String and passes matching values. The two Lean columns count accepted
applications out of eight for each row. The last columns count displayed
diagnostics from each checker. Both tools gave the same counts.

| Call | Upper bound in the callable signature | Lean from source | Lean from callable | Default | With hints |
| --- | --- | ---: | ---: | ---: | ---: |
| Pair.new | First slot | 4 | 4 | 0 | 8 |
| Other.new | Second slot | 4 | 4 | 0 | 8 |
| Plain.make | Second slot | 4 | 4 | 0 | 8 |
| Plain.fixed | String | 4 | 4 | 0 | 4 |

Four individual decisions differ between the source and the generated
signature of `Pair.new`. Two go in each direction. The same number of
accepted calls hides the change. All 24 variable-bound calls generated
`Ruby::TypeArgumentMismatchError` hints. With a fixed upper bound only
the four Integer arguments for `B` triggered a hint.

A separate in-process TracePoint probe follows Steep's
`TypeConstruction#try_method_type`. It reads the parsed type arguments,
the method type, the earlier arguments, the operands of the upper-bound
comparison and the substitution used for the instantiated signature.
The test compares Scarp's CLI messages to those operands. The internal
trace is specific to Steep.

For `Plain.make` with three explicit String types, Steep has already
collected two `::String` arguments when it compares `::String` to the
variable `P`. The failed comparison yields the substitution
`[::String, ::String, untyped]` and the method type
`(::String, untyped) -> ::Pair[::String]`. This also happens with a
fresh initializer parameter, independently of the capture above.

### Seven controls outside the matrix

* A short and a long type argument list for `Pair.new` produced
  `Ruby::InsufficientTypeArgument` and `Ruby::UnexpectedTypeArgument`
  at the hint threshold. A missing value argument produced
  `Ruby::InsufficientPositionalArguments` at both thresholds.
* All four callees were also invoked with three explicit String types
  but an actual Float as the second value. Only the fixed bound gave
  `Ruby::ArgumentTypeMismatch` at the default threshold. Each
  variable-bound case still had the type argument hint. CRuby ran the
  two constructor calls with a provider recording the Float.

```ruby
Other.new("a", 1.5)   # $ String, String, String
Plain.fixed("a", 1.5) # $ String, String, String
```

### Conditional prediction

[BoundCall.accepted_iff](Rbs/BoundCall.lean) establishes that the
supplied list must have exactly three arguments and that every value
of the final domain fits the instantiated upper bound. `arity_iff`
separates short and long lists. `capture_iff` proves that substituting
the first slot for the second preserves the accepted applications
for every possible final domain exactly when those two earlier
domains have equal meanings.

The model receives the projected bound and explicit type domains.
[The test](test/method/bound_call.rb) checks both projections for each
of the 38 explicit applications in the kernel. Value errors, diagnostic
thresholds, name resolution and recovery through `untyped` are separate
Ruby observations. The checks here concern the explicit application
path in the pinned tools.

```sh
lake build Rbs.BoundCall
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/bound_call.rb
bundle exec ruby test/method/bound_call.rb
```

The report contains the exact calls, both bound projections and the
observed signatures, comparisons and diagnostics. Use `--lean` to print
the generated checks instead.

## Two independent stages

Take `Pair.new("a", "b") # $ Integer, String, String`. The initializer
requires the third type to fit the second, so String fits. After generating
`.new`, the bound refers to the first parameter. Supplying the actual type
for that parameter gives Integer, so the call fails. If the checker compares
String to an unresolved type variable, both versions of the signature fail.

[Four workers](script/bound_stages.rb) check the same calls as above.
Each process loads RBS 4.2.0 and Steep 2.1.0. The first switch uses
the [root substitution experiment](script/bound_rename.rb) while
generating the method. The second applies Steep's substitution for the
preceding arguments to the upper bound, immediately before the explicit
type argument comparison in `try_method_type`. A trace point changes
that local variable in this process. Another probe observes the actual
operands and result of `no_subtyping?`. The report includes the
generated method type and the signature used after instantiation.

| Worker | Differences from source out of 32 | Differences from generated type out of 32 | Float value errors out of 4 |
| --- | ---: | ---: | ---: |
| Installed | 12 | 12 | 1 |
| Rename the root | 12 | 12 | 1 |
| Apply the earlier arguments | 4 | 0 | 4 |
| Both | 0 | 0 | 4 |

The four differences in the third row all concern `Pair.new`.
Two valid calls failed, and two invalid calls passed. All four Float
controls use String in every type slot, so they cannot distinguish
the two possible references. Every worker also retained the diagnostics
for the two incorrect type argument counts and the missing value.

[The test](test/method/bound_stages.rb) compares every diagnosis,
substitution and instantiated signature. It checks the 144 observed
comparisons in Lean, including the Float controls. The separate Scarp
0.1.0 CLI with hints matched the installed worker's diagnostic codes
and lines. The experimental changes run inside the Steep workers.

[BoundStages.both_iff](Rbs/BoundStages.lean) proves that the projected
shadowing initializer agrees with the source for all triples of reader
domains exactly when both switches are enabled. Integer, String, String
witnesses every other configuration. The projection uses `none` for
an unresolved variable and requires a concrete bound for a successful
comparison. With a supplied bound, `applied_iff` relates the comparison
to `BoundCall.judge`. For a fixed upper bound, `fixed` proves that either
setting of the substitution switch gives the same decision. These
claims assume the reported slot and the two earlier domains as inputs.
The Ruby experiments establish the observed behavior on this corpus.

```sh
lake build Rbs.BoundStages
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/bound_stages.rb
bundle exec ruby test/method/bound_stages.rb
```

Pass `--lean` to the report script to print the replay of the observed
comparisons.

## Recovery after a failed first bound

Consider these two method signatures and the corresponding calls.

```rbs
class Plain
  def self.chain: [P < String, B < P] (P, B) -> B
  def self.fixed: [P < String, B < String] (P, B) -> B
end
```

```ruby
Plain.chain(1, "a") # $ Integer, String
Plain.fixed(1, "a") # $ Integer, String
```

Both violate the first bound. The first method also requires String
to fit Integer. The second method has an independent String bound.

[The experiment](script/bound_recovery.rb) records both comparisons
per call. In the installed Steep 2.1.0 worker the first failure puts
`untyped` in the substitution. The second argument of `chain` is
compared with the variable `P` and rejected. In the separate worker
that applies the earlier substitution, the comparison succeeds against
`untyped`. This leaves the instantiated signature
`(untyped, ::String) -> ::String`. For `fixed` both workers obtain this
same signature by comparing String with String.

These are all four cases with an invalid first type in the worker
that applies earlier arguments. Each row has a failed first comparison.

| Method | B | Bound using supplied P | Second decision using supplied P | Observed upper | Observed second decision |
| --- | --- | --- | --- | --- | --- |
| chain | Integer | Integer | pass | untyped | pass |
| chain | String | Integer | fail | untyped | pass |
| fixed | Integer | String | fail | String | fail |
| fixed | String | String | pass | String | pass |

Following a failure, a successful comparison with `untyped` can coincide
with either answer under the original arguments. The fixed constraint
still has enough information to determine its own answer.

### What the comparison establishes

[BoundRecovery](Rbs/BoundRecovery.lean) models two supplied reader
domains and an arbitrary fixed first bound. The second bound can
reference the first slot or hold another fixed domain. A pending
variable rejects the comparison, a recovered operand lets it proceed,
and a concrete bound uses domain inclusion. These are the comparison
policies observed in the two Steep workers on this fixture.

* `valid_iff` proves that keeping the first decision and the result after
  applying the earlier substitution suffices to decide both original
  constraints. Each constraint quantifies over all admitted values.
* `gap_iff` proves that after the second comparison succeeds in this
  model, the complete application fails exactly when the first check fails.
* `unsupported_iff` characterizes success without a concrete upper bound.
  It requires a dependent bound and a failed first check.
* `supported_iff` identifies when the observed upper supplies evidence
  for the original second constraint, including a fixed bound after a
  failed first check.

The model takes the declared dependency, domains and substitution
policy as inputs. Diagnostics, instantiated signatures and runtime
outcomes come from the following separate measurements.

### Calls, diagnostics and execution

[The test](test/method/bound_recovery.rb) covers the eight combinations
of two methods and two Integer or String arguments. It repeats the
matrix with a Float replacing each value argument in turn. Lean replays
96 comparisons across two workers. The worker applying the arguments
continued through `untyped` six times. Three of these six would have
passed the original second comparison. Both workers retained every
first comparison result.

The unmodified Steep and Scarp CLIs each emitted 30 type argument hints
and six Float errors across 24 calls. The experimental Steep worker
recorded 21 type argument mismatches and nine Float errors. The worker
changes run in an isolated Ruby process.

Both CLIs accepted a separate provider even with hints enabled. Each
method executes `p.upcase` before returning `b`. In the eight original
calls without Float replacements, neither CLI emitted default diagnostics.
In CRuby all four calls with Integer first raised `NoMethodError` on
`upcase` before returning. The other four returned the second argument.

```sh
lake build Rbs.BoundRecovery
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/bound_recovery.rb
bundle exec ruby test/method/bound_recovery.rb
```

Use `--lean` on the report command to print the generated replay.

## Where the call fails

Keep the two [recovery signatures](#recovery-after-a-failed-first-bound)
and the eight clients. Each client assigns the result to a local and
then calls `upcase` on that value. For example,

```ruby
out1 = Plain.chain(1, 2) # $ Integer, Integer
out1.upcase
```

[Three providers](script/bound_client.rb) all return the second argument
`b` on normal completion. One calls `p.upcase` first, another calls
`b.upcase` first, and the last immediately returns `b`. Integer values
1 and 2 distinguish the two arguments even when their types coincide.
The String arguments are `"p"` and `"b"`.

### Observed outcomes in CRuby

Each row covers both methods with all four pairs of types. The columns
count mutually exclusive outcomes.

| Provider body | Failure on p | Failure on b inside provider | Failure in client | Client returned "B" |
| --- | ---: | ---: | ---: | ---: |
| Call p.upcase then return b | 4 | 0 | 2 | 2 |
| Call b.upcase then return b | 0 | 4 | 0 | 4 |
| Return b | 0 | 0 | 4 | 4 |

The last two rows have identical final values or matching exceptions
by class, operation and receiver on every call. On four calls the local
receives 2 in the last row and stays at its initial sentinel in the
middle row. The experiment records the first backtrace location for
each `NoMethodError` and independently checks whether the assignment
completed. The consumer uses the same expression for each provider.

### What the checkers see

The installed Steep and Scarp CLIs accepted each provider even with
hints enabled. Against the shared signatures, both reported ten type
argument hints and no default diagnostics on the eight clients.
The installed Steep service typed six return expressions as `untyped`
and two as String. The local receivers of `upcase` inherited those types.

With the earlier substitution experiment, the Steep worker reported
one Integer, four String and three `untyped` return types. It flagged
`out1.upcase` with `Ruby::NoMethod`. For that input, CRuby actually
reached the client call only in the third provider. The first two
failed earlier. These client checks take the signature as input.
The provider bodies are checked separately.

### A precise observation boundary

[BoundClient](Rbs/BoundClient.lean) models an operation whose success
is a fixed predicate of a value. On completion the provider returns the
second value. The client applies the operation to that value.
`sites_iff`, `delivered_iff` and `ok_iff` characterize each failure,
delivery to the client and success. `valid_ok` proves success for all
three providers under either original pair of bounds, assuming the
operation succeeds exactly on the cap domain and each argument belongs
to its supplied type.

`same_result` proves that inserting an operation on the second value
preserves the final observation of a value on success or no value on
failure. `relocate_iff` shows that including the exception site makes
these versions equal exactly when the operation on that value succeeds.
The model assumes repeated evaluations agree on success. Side effects,
object identity and changes to method lookup require separate checks.
[The test](test/method/bound_client.rb) replays all 24 observed failure
sites or successes and the assignment decisions in Lean. Ruby checks
the actual successful values and exception receivers.

```sh
lake build Rbs.BoundClient
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/bound_client.rb
bundle exec ruby test/method/bound_client.rb
```

Use `--lean` on the report command to print the generated replay.

## A forward reference in Array.try_convert

[The probe](script/array_convert.rb) reads the singleton method from
RBS 4.2.0 using `DefinitionBuilder` and checks its source location in
`core/array.rbs`. It obtains these overloads.

```rbs
def self.try_convert: [A < ::Array[U], U] (A array) -> A
                    | [U] (::array[U] ary) -> ::Array[U]?
                    | (untyped) -> ::Array[untyped]?
```

The first bound contains a variable referring to the **later**
parameter U. The probe also copies that first method type into a
single-overload class called `Plain` to separate bound handling from
overload selection.

### Ordinary calls

For each call the Steep worker records the candidate declaration,
the method type actually used and the type of the result expression.
The three workers agree on all eight ordinary calls.

| Input | Array overload | Array result type | Plain result | CRuby Array.try_convert |
| --- | --- | --- | --- | --- |
| `["s"]` | first | Array[String] | Array[String] | same object |
| `[1]` | first | Array[Integer] | Array[Integer] | same object |
| `ArrayConvert::Box.new` | second | Array[String]? | argument error | same array returned by to_ary |
| `"s"` | third | Array[untyped]? | argument error | nil |

The box exposes `to_ary: () -> Array[String]`. CRuby called it once.
The ordinary core calls produced no diagnostics from either Steep or
Scarp. Both reported the two argument errors in the isolated control.

### Explicit type arguments

```ruby
Array.try_convert([1]) # $ Array[Integer], Integer
```

The first overload requires `Array[Integer]` to fit `Array[U]`. Steep
compared against the variable U inside the array while checking A.
The earlier arguments list was empty. After that failed comparison,
the observed substitution was `[untyped, Integer]` and the selected
method type was `(untyped) -> untyped`. The recorded declaration
still identified the first overload.

Each owner receives six calls. A ranges over the three types
String, Array[String] and Array[Integer]. U ranges over Integer and
String. The two owner variants gave the same decisions on every pair.

| Steep worker | Operand for the first bound | Accepted comparisons out of 12 | Calls with concrete array result |
| --- | --- | ---: | ---: |
| Installed | Array[U] | 0 | 0 |
| Apply earlier arguments | Array[U] | 0 | 0 |
| Apply the full explicit list | Array[Integer] or Array[String] | 4 | 4 |

The installed Steep and Scarp CLIs emitted one hint on each explicit
call and no default diagnostics on these twelve calls. The experimental
worker applies the supplied arguments to the upper bound at the point
of comparison. Its four accepted comparisons match the declared array
element type in both owner variants. This experiment uses a complete
two-argument list with an unconstrained U. The handling of dependent
cycles and omitted arguments is open.

### Proof and replay

[ArrayConvert.forward_iff](Rbs/ArrayConvert.lean) characterizes the
first upper bound for a scalar or array input A. For a supplied U,
the decision succeeds exactly when every value of A is a readable
array of U. The proof uses [GenericArray.read_iff](Rbs/GenericArray.lean)
for arbitrary finite arrays. A failed comparison yields a scalar or
singleton array witness. `witness_some` and `witness_none_iff` prove
the witness and its absence correspond to the specification.
`unresolved_iff` shows when the observed policy of rejecting a pending
bound agrees with the decision after substitution.

[The test](test/method/array_convert.rb) replays 36 comparisons in Lean.
It also checks six concrete input examples against the source type and
instantiated bound with RBS::Test. Each example agrees with the decision
for its projected type. The Ruby observations cover overload choice,
inference, object identity and conversion. Lean takes the type shapes
as inputs and checks the bound for read access. Writes through an
alias have [additional obligations](ARRAYS.md).

```sh
lake build Rbs.ArrayConvert
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/array_convert.rb
bundle exec ruby test/method/array_convert.rb
```

Pass `--lean` to the report command to print the kernel replay.

[Writing through this result](ARRAYS.md#appending-through-the-result-of-arraytry_convert)
exposes a separate risk. Even a valid concrete result type can allow
an append that changes the element type seen by the original caller.

## Reading an explicit type argument list

```ruby
a = Hash.try_convert({1 => "s"}) # $ Integer, String
a.fetch(1).bit_length

b = Hash.try_convert({1 => "s"}) # $ (Integer), String
b.fetch(1).bit_length
```

Both calls to `bit_length` raise `NoMethodError` on the string
`"s"`. Steep 2.1.0 and Scarp 0.1.0 report the first at their default
threshold. For the second, enabling hints reveals
`Ruby::InsufficientTypeArgument` at the conversion.

[The probe](script/type_arguments.rb) checks the first core overload,
`[K, V] (::hash[K, V] hash) -> ::Hash[K, V]`. Neither type parameter
has a bound. The difference occurs before checking any bounds.

### Which arguments reach the call?

For the two explicit lists, Steep selects the same declaration. The
observed substitutions and the type of the fetched value differ.

| Comment after the dollar sign | Arguments read | Result type | Type after fetch |
| --- | --- | --- | --- |
| Integer, String | Integer and String | Hash[Integer, String] | String |
| (Integer), String | Integer | Hash[untyped, untyped] | untyped |
| Integer, (String) | Integer and String | Hash[Integer, String] | String |

The experiment obtains the intended entries by parsing the whole list
as the elements of an RBS tuple. It subtracts the opening bracket from
the character offsets and checks every source slice. In the second row,
the first span covers `Integer` at positions 1 through 7. The next
character at position 8 is `)`. Steep's `each_rbs_type` searches for
optional whitespace followed by a comma starting at that end position.
It stops before reading String. In the third row the closing parenthesis
follows the final entry, so both entries have already been read.

The Steep observation records the actual values and spans returned by
`TypeApplication#types`, the arguments used by `try_method_type`, the
selected declaration and instantiated type, and the type at `fetch`.
The Scarp measurement covers its CLI diagnostics on the same source.

### Ten runtime checks

[The regression](test/method/type_arguments.rb) combines one ordinary
call and nine applications with explicit types. Both CLIs caught six
invalid calls to `bit_length`. These include the ordinary call and
five explicit lists with a visible first separator. An optional
`(Integer)?`, `Array[(Integer)]`, and a nested `Hash[Integer, String]`
retain that separator. When grouping the entire first type, the
single and double Integer groups and the grouped Array and Hash
keys all lost the second argument. These four cases produced only
the arity hint. CRuby raised on the same receiver in all ten runs.

### What follows from the spans

[TypeArguments](Rbs/TypeArguments.lean) takes an ordered list of
entries with a flag at each reported end position. Each flag indicates
whether the separator is visible there. `read_prefix` proves the
scanner returns an initial segment of that list. `all_iff` proves that
it preserves the whole ordered list exactly when each nonfinal entry
has a visible separator. `arity_iff` establishes that retaining the
count is equivalent under this prefix rule. The argument uses no
uniqueness assumption on values.

The Ruby adapter supplies the intended entries and the observed
separators. Its fixtures use built-in names with known normalization.
Lean replays all nine explicit lists against the observed arguments.
Changing one separator flag while retaining the original trace makes
the generated equality fail. The model assumes correct individual
parses and ordering. Resolving type names, reporting spans and
inferring method types remain Ruby observations.

```sh
lake build Rbs.TypeArguments
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_arguments.rb
bundle exec ruby test/method/type_arguments.rb
```

Use `--lean` to print the generated equalities.

## Rechecking argument spans in the original buffer

[The comparison](script/type_argument_span.rb) starts two Ruby processes
with Steep 2.1.0 and RBS 4.2.0. One uses the installed parser. In the
second, a local override of `each_rbs_type` parses the complete annotation
inside a tuple and obtains an ordered list of types. It projects each
span to the original buffer, parses that range again and requires the
same type, spelling and extent. Only after every entry passes does it
resolve the names in Steep's original context. On unsupported input the
worker delegates to the installed parser. The experiment ends when
the worker exits. The gem files stay unchanged.

### Observations

The earlier ten calls are joined by four controls. These have a comma
inside a Unicode string literal, with and without outer parentheses,
a grouped union and parentheses nested inside a Hash key type.
Every client is also checked with a valid `upcase` in place of the
invalid `bit_length`. The numbers below come from the Steep service.

| Outcome | Installed | Grouped worker |
| --- | ---: | ---: |
| NoMethod diagnostics on 14 bit_length calls | 8 | 14 |
| Arity hints on the same calls | 6 | 0 |
| NoMethod diagnostics on 14 upcase calls | 0 | 0 |
| Arity hints on the same controls | 6 | 0 |

[The test](test/method/type_argument_span.rb) verifies the type arguments
and the fetched type for each call. The worker recovered the four missing
errors from the original corpus and the two new grouped cases.
All fourteen `bit_length` calls failed in CRuby on the string `"s"`.
These results compare two Steep processes. The Scarp observations above
apply to the original ten inputs with its installed parser.

### Why a newline matters

The worker passes `"[" + text + "\n]"` to the RBS parser. In
`(Integer), String # extra`, a closing bracket appended directly
after the text becomes part of the comment. With the newline, both
types are visible. A literal containing `"#,"` keeps both punctuation
characters. In `String # note, Integer`, the comma belongs to the
comment and the worker finds just String.

The nine syntax probes also include a trailing comma, which the tuple
grammar accepts. For a missing separator, a doubled separator or an
unclosed group, the worker uses Steep's original path. The reported
argument list can then be incomplete or absent. The candidate handles
the intersection of the tuple grammar and types that round-trip
through their original ranges. These probes leave the general grammar
of malformed type applications open.

### Coordinates and proof boundary

The spans are half-open character ranges. In `("🍀,"), String` the
second type is at offsets 8 through 13. A byte offset would start
at 11. The adapter checks that each type belongs to the original
buffer, compares the actual source slices and rejects this byte drift.

[TypeArgumentSpan.project_eq](Rbs/TypeArgumentSpan.lean) proves that
for any source prefix, annotation, remaining text and synthetic suffix,
a range inside the tuple body selects the same characters after projection.
Each endpoint becomes the annotation's original start plus its tuple
offset minus one. `project_bounds` proves that the interval stays in
the annotation and has the same length. The generated checks replay
52 spans from 13 annotations with two types and two consumer variants.
The Ruby side supplies the parser's ranges and validates the resolved
types. The proof covers the coordinate transformation on lists of
characters. Byte positions and LSP encoding conversions are separate
observations.

```sh
lake build Rbs.TypeArgumentSpan
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_span.rb
bundle exec ruby test/method/type_argument_span.rb
```

Use `--lean` to inspect the projected endpoint and substring checks.

## Which call owns an explicit type argument comment?

[The ownership probe](script/type_argument_owner.rb) inventories
`# $` comments and eligible call selectors with Prism.
It compares the comment line and the name, line and character column
of the receiving selector with the `:tapp` nodes that Steep inserts.
All 8 comments in the 109 installed RBS 4.2.0 Ruby files and all 36 in
the 142 Steep 2.1.0 Ruby files had one observed owner. Nine separate
controls include a chained send, safe navigation, a selector after a
multibyte literal and a detached comment. A comment on the line of
`outer(inner())` goes to `outer`.
With `one(); two()` on one line the same comment goes to both siblings.

### Editing RBS::Buffer#lines

The probe extracts the installed method and the signatures of its
fields from RBS 4.2.0, and compares these source variants with both
checkers. The extra `keep` method returns its input and has signature
`[A] (A) -> A`.

| Variant | Steep's observed owner | Steep's body type | Diagnostics from Steep and Scarp |
| --- | --- | --- | --- |
| Installed brace block | `map` | `Array[String]` | None |
| `do` block with comment at `map` | `map` | `Array[String]` | None |
| `do` block with comment after `end` | None | `Array[String]` | None |
| `keep` on an earlier line than the annotated `map` | `map` | `Array[String]` | None |
| `keep(map(...))` on the annotation line | `keep` | `String` | Argument and method body mismatches |
| Block with an integer fallback and an annotated `map` | `map` | `Array[String]` | Block body mismatch |
| Same fallback with comment after `end` | None | `Array[String \| Integer]` | Method body mismatch |

The last two variants store the result of `map` in a local before
returning it, so the method's return contract cannot supply the same
block context as the explicit type argument.
Each tested reformat retains the text `# $ String`.
CRuby runs the extracted methods on subclasses of the installed
`RBS::Buffer`. All seven produce the same answers for an empty
buffer, a multibyte buffer with a trailing newline and an ordinary
nonempty buffer. A deliberately overridden out-of-range `ranges`
makes the original fallback raise and both integer fallbacks fail at
the consumer's `upcase`, wherever the comment attaches.

### Proof and known boundaries

[TypeArgumentOwner](Rbs/TypeArgumentOwner.lean) proves that an eligible
selector on the comment line owns the comment exactly when no eligible
ancestor on that line consumes it. The preservation check compares all
owner positions. The replay uses measured selector coordinates for the
installed sources and stable method names for the local variants, which
contain distinct selector names. The test replaces the measured owner
`keep` with the stale `map` observation and requires Lean to reject it.

The projection models ordinary selectors. In four other measured
controls Steep skipped a selector that was physically on the comment
line. These are calls inside multiline `Data.define` and `Struct.new`
arguments, a default argument on the method header's last line and a
superclass expression. The tests replay these disagreements explicitly.
The proof takes eligible selectors and paths as inputs. The Ruby
comparison checks their projection on the installed corpus and does
not establish the parser correspondence for arbitrary Ruby syntax.

```sh
lake build Rbs.TypeArgumentOwner
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_owner.rb
bundle exec ruby test/method/type_argument_owner.rb
```

Use `--lean` on the probe to print the replay.

## Factory call arguments and explicit annotations

[The guard probe](script/type_argument_guard.rb) compares Prism's send
locations with Steep 2.1.0. At `Data.define` and `Struct.new`, the
comment is suppressed on lines strictly between the start and end of
the send expression. The first line can annotate the factory call,
and the last line can annotate a nested call. The suppression is based
on spelling and call syntax. It applies to `::Data.define`, while
`Lib::Data.define`, a different constant holding `Data`, and
`Data&.define` leave the nested annotation available in the controls.

The end of the send expression excludes the attached Ruby block.
A comment inside the block can still annotate a call even when the
factory's multiline argument list suppresses a comment just above it.
Of fourteen controls, one places both comments on the same factory and
checks that only the block call receives an annotation.

### Two installed declarations

The probe reads the installed factory calls in
`Steep::Locator::NodeResult` and `RBS::Test::CallTrace`, and keeps the
field order and options, including `keyword_init: true`. Each original
field name remains a symbol at run time. The final field passes through
a helper with signature `[A] (A) -> A`, then the same
`# $ String` comment is put inside the argument list or on the line
that closes it.

| Factory | Comment on an interior line | Comment on the closing line |
| --- | --- | --- |
| `Data.define` | No observed annotation and no diagnostics | `pick` receives String and both checkers report two argument mismatches |
| `Struct.new` | No observed annotation and no diagnostics | `pick` receives String and both checkers report one argument mismatch |

CRuby produced the same field names and values for all four
variants. The mismatch at the helper occurs only when the explicit
String argument is read. Data's requirement for a Symbol field also
raises an argument mismatch in that static type check.

### What the replay checks

[TypeArgumentGuard](Rbs/TypeArgumentGuard.lean) proves the conditions
for masking a projected descendant. First and last lines are eligible
with respect to this guard, and so is an independent selector on the
same line. The previous ownership model then selects recipients among
the remaining candidates. The replay rejects a mutated guard whose
last line would incorrectly erase a checked argument.

The projection assumes ordinary contiguous send and selector ranges.
An interpolated heredoc can place a selector physically inside a
different, later argument's range. Two controls show that Steep does
not attach this comment even with an ordinary, unguarded callee. The
replay records this gap separately to distinguish it from a factory
rule. Default arguments and superclass expressions also need separate
traversal rules.

```sh
lake build Rbs.TypeArgumentGuard
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_guard.rb
bundle exec ruby test/method/type_argument_guard.rb
```

Use `--lean` on the probe to print the replay.

## Explicit annotations around Ruby declarations

[The header probe](script/type_argument_header.rb) separates three
locations. Steep skips the class or module name expression and the
superclass expression. In a method declaration it removes the comment
on the last line of the argument list while visiting the arguments and
the singleton method receiver. With no argument list it uses the method
name line. The method body still has the original comments. A
`class << receiver` expression follows ordinary selector rules in the
tested controls.

Sixteen controls compare earlier and final lines in optional positional
and keyword parameters, a singleton receiver with and without
parentheses, and a class whose superclass and body contain calls on
the same line. A Data factory nested inside an earlier default also
checks that the two restrictions compose.

### Two default argument edits

The actual `RBS::Types::Variable#free_variables(set = Set.new)` method
has the optional parameter `Set[Symbol]`. The probe reformats its
default into two lines and annotates the factory call with
`# $ String`. With the closing parenthesis on the next line, Steep
records an instantiated return type of `Set[String]` for the
constructor. With the comment on the line of the closing parenthesis,
Steep does not instantiate the constructor from that explicit argument.
Both Steep and Scarp returned clean diagnostics in these two variants.

A minimal helper `pick` with signature `[A] (A) -> A` makes the same
edit visible in diagnostics. Both tools report passing a Symbol to a
String parameter when the annotation is read, and neither reports it
when the comment is suppressed. CRuby results agree within each pair.
The real `free_variables` variants add the same symbol to an explicitly
provided set and return that set by identity.

### What is checked

[TypeArgumentHeader](Rbs/TypeArgumentHeader.lean) models removing a
projected header subtree or suppressing one comment line within it.
It proves that a different line remains eligible under a line
restriction and that the header and factory filters commute on the
projected selectors. The replay compares observed owners in all four
edits and rejects a stale parameter end line. These conclusions concern
the projected selectors and observed type-checker results. They do
not derive the behavior of either parser for all Ruby source.

```sh
lake build Rbs.TypeArgumentHeader
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_header.rb
bundle exec ruby test/method/type_argument_header.rb
```

Use `--lean` on the probe to print the replay.

## Explicit annotations inside interpolated strings

[The interpolation probe](script/type_argument_heredoc.rb) inventories
the source ranges of the ancestors of each Prism call selector.
Steep visits an expression for a type comment only if the line falls
inside its recorded range. The interpolation body of a heredoc is
physically after the heredoc opener, while the AST expression range
of that string ends on the opener line in the tested cases.

In the standalone heredoc, a nested call on an interpolation line
has no observed annotation. Its equivalent inside an ordinary quoted
string does. Putting a heredoc next to a regular send or a
`Data.define` argument does not expose the nested comment. A comment
on the outer call's opener line still annotates that call. Text
resembling a comment inside a single-quoted heredoc is not a Ruby
comment in the independent inventory.

### The installed RBS CLI banner

This probe extracts the usage heredoc and command list from
`RBS::CLI`. It adds `# $ String` to the call interpolating
`COMMANDS.join(", ")`, and converts the result to an ordinary quoted
string while preserving the decoded text. CRuby produces identical
banner bytes in the original, annotated heredoc and quoted variant.

The annotation inside the heredoc has no receiving call in Steep.
In the quoted string it attaches to `join`. Both Steep and Scarp
then emit an unexpected type argument hint, because that overload of
`join` has no explicit type parameters. Their usual diagnostics
are empty in all three variants.

### Proof and scope

[TypeArgumentRange](Rbs/TypeArgumentRange.lean) proves that an
enclosing projected range that ends before the comment line
excludes that selector. It also proves that this condition can be
combined with the previous header and factory restrictions in
either order. The replay checks six interpolation controls and three
variants of the installed banner. Widening the projected ranges
to include the annotated heredoc call makes Lean reject the
observed absence of an owner.

The theorem takes the projected ancestor paths and line ranges
as input. The independent Ruby comparison checks the agreement between Prism
and Steep's parser on the observed syntax variants.

```sh
lake build Rbs.TypeArgumentRange
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_heredoc.rb
bundle exec ruby test/method/type_argument_heredoc.rb
```

Use `--lean` on the probe to print the replay.

### Comparing calls with their resolved type arguments

[The paired probe](script/type_argument_pairs.rb) assigns a literal
symbol to each fixture call, independently of its selector spelling,
position and annotation. Prism supplies the label and selector
coordinate. Steep's parsed `:tapp` nodes and calls to
`try_method_type` establish which sites actually read type arguments.
The observed type element spans must match the independently parsed
argument spans. Steep reports qualified names and expands aliases
using the environment of the active call.

Two sibling sends can use the same comment. In
`pick(:left); pick(:right) # $ String, Integer`, both sends read the
argument vector. The shared `TypeApplication#node` points to
the right send during both reads. The probe reads the receiving
selector from the active call frame and confirms both attachments
against Steep's parsed nodes.

The baseline call list stays the same when the two argument vectors
are swapped. The multiset of argument vectors also stays the same.
Another edit reverses the calls and retains the argument vectors in
source order. The call set and the ordered list of vectors still
match, while both associations change. Reordering the calls with
their original comments preserves both associations. A line break with the
comment on the opening call line preserves the association. A
comment on the closing line detaches it, and combining nested
calls on one line can transfer it to the outer call.

The same `# $ choice, Symbol` comment on the same labelled call
resolves differently when moved from Left to Right. Changing
the alias definition in Left also changes the expanded type
while retaining the same qualified alias name. In all fourteen
fixtures, both checkers emitted no default diagnostics and CRuby
returned the expected result. Runtime results stayed the same
across the compared edits.

[TypeArgumentPairs](Rbs/TypeArgumentPairs.lean) proves that the
comparator reports preservation exactly when the observed keys are
unique and every key looks up the same ordered vector. A reported
difference gives a call key and its respective old and new vectors,
with absence represented explicitly. Separate projections can
reconstruct a pairing when they share a validated order. The replay
rejects a deliberately incorrect join and reports ambiguity for two
observations with the same label.

The result depends on correspondence between versions and on complete
observations for the calls in scope. The fixture checks uniqueness
of the literal labels, with one duplicate as an ambiguity control.
The observed type text represents checker output and its alias
expansions. The Lean comparator treats its input vectors as data.

```sh
lake build Rbs.TypeArgumentPairs
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_pairs.rb
bundle exec ruby test/method/type_argument_pairs.rb
```

Use `--lean` on the probe to print the replay.

### Transporting a call selector through a replacement

[The replacement probe](script/type_argument_edit.rb) reuses the
installed `RBS::Buffer#lines` method and its signature, along with
the prior CRuby harness. It records a contiguous replacement as a
prefix, removed bytes, inserted bytes and suffix. Prism independently
finds the selector on `ranges` in each version. The paired probe
reads the attachment and the ordered argument vector in Steep.

The original `map` selector ends at the start of the replacement
that changes its block from braces to `do` and `end`. Keeping
`#$ String` on the opening line retains the original argument.
Putting it on the closing line detaches it. Inserting an earlier
line with a second `map` and a multibyte comment shifts the
original selector by the inserted byte count. The local parser
coordinates and resolved argument are checked at the original
call's new location. A replacement of `map` by `collect` crosses
the selector interval and stops the correspondence check. Steep
still reads String at that changed selector, and both checkers keep
the same default diagnostics. CRuby reproduces its original array
of lines, including the Unicode input, and the same range-error
path across all variants.

[EditTransport](Rbs/EditTransport.lean) proves that a transported
span preserves its bytes. A range through the replacement is
rejected. This checks the byte interval through one concrete
edit. In the replay, a separate parser observation identifies
the new interval. The replay rejects substituting the earlier
same-spelling selector for the transported original. The paired
comparison keeps its own statements about the ordered arguments
at the identified call.

```sh
lake build Rbs.EditTransport
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_edit.rb
bundle exec ruby test/method/type_argument_edit.rb
```

Use `--lean` on the probe to print the replay.

### Outer annotations can change the factory mask

[The precedence probe](script/type_argument_precedence.rb) checks
sixteen clients across Data.define and Struct.new, with optional
opening type applications, closing assertions and block bodies.
At each argument site, the same explicit String is incompatible
with the Integer value supplied to a generic method. The checkers
only report the mismatch when that inner type application is read.
CRuby returns the same member list throughout.

Without an opening type application or a closing assertion on the
bare factory call, the ordinary factory mask drops the interior
comment. A terminal assertion on the bare call takes precedence
over its opening application and lets the inner application
through. With a block, a terminal assertion instead wraps the
block and visits the child send. That send still uses the
ordinary factory mask if its opener has no application. The
block body keeps its own application in all tested forms.

With both annotations on a factory with a block, the child send
has a type application in Steep's AST while the method application
trace omits its argument vector. The trace still reads the inner
and block body vectors. The replay rejects an observation that
reports a method read simply because this outer attachment exists.

The closing assertion has to reach the factory or its block.
An array ending on the same line consumes that assertion and
leaves the inner comment suppressed. In that array, an opening
application on the factory can still expose the inner comment.
The assignment and return wrappers pass their closing assertion
to the factory in the observed forms.

[TypeArgumentPrecedence](Rbs/TypeArgumentPrecedence.lean) proves
the attachment and consumption conditions for these observed
shapes. It treats a closing assertion as one already available to
the factory expression. The wrapper controls check where that
premise holds.

```sh
lake build Rbs.TypeArgumentPrecedence
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_precedence.rb
bundle exec ruby test/method/type_argument_precedence.rb
```

Use `--lean` on the probe to print the replay.

### An unchanged explicit argument can specialize a different block

[The map specialization probe](script/map_specialization.rb)
checks the installed `RBS::Buffer#lines` method against two
dependency signatures. The client supplies `#$ String` to the
same call on `ranges`. The probe writes the same Ruby source and
changes the declared receiver from `Array[Range[Integer]]` to
`Array[Integer]`. It checks the method in isolation, using
the dependency signature for `ranges`. The CRuby probe loads
the original `RBS::Buffer`.

Prism identifies the selector, and the checker trace pairs it
with its read argument. `typing.call_of` supplies the selected
declaration and instantiated method type. The probe confirms
that Steep selected the installed block overload of `Array#map`.
The explicit String, declaration, block result and method
result stayed the same. The instantiated block argument
changed from `Range[Integer]` to Integer. Steep and Scarp
reported no default errors on the original block, and CRuby
produced the same lines and range-error path. RBS::Test accepted
the original ranges signature and rejected the altered one
on three actual buffer inputs.

The narrower block calls `_1.begin.to_s`. This checks under
the original signature. Both checkers report `Ruby::NoMethod`
under the altered signature, while CRuby produces the same
result under either signature.

[MapSpecialization](Rbs/MapSpecialization.lean) projects the
receiver's element type into the block argument and the explicit
method type argument into the block result and array result.
It proves that a shared explicit argument gives a shared result
type and permits different block arguments when the receiver
element differs. The replay pairs the stable call key with
String in both variants and rejects a stale block contract.

```sh
lake build Rbs.MapSpecialization
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/map_specialization.rb
bundle exec ruby test/method/map_specialization.rb
```

Use `--lean` on the probe to print the replay.

### Lifting type argument comment positions across CRLF

[The line endings probe](script/type_argument_line_endings.rb)
compares the installed `RBS::Buffer#lines` with LF and CRLF
source, with a preceding multibyte literal and with a lone
carriage return. The pinned parser reports comment offsets in
its normalized character buffer. Steep then uses those offsets
in an RBS buffer containing the original source.

The multibyte CRLF variant places the comment at original byte
153 and original character 150. The parser places it at
normalized character 145. Applying the latter offset to the
original source produces the wrong slice. Steep attaches
`#$ String` to map in all three LF variants and reads String
at the call. It sees neither an attachment nor a method read
in the three CRLF variants. Both checkers keep the same default
diagnostics and CRuby returns the same lines and range error.

The probe lifts the parser slice to the original character
range. It verifies the original byte position independently
through Prism and preserves the lone carriage return.
Feeding the lifted comment into Steep's standalone type-node
insertion recovers the map attachment in each normalized AST.
These observations use the installed checker independently
from the isolated insertion replay.

[LineEndings](Rbs/LineEndings.lean) proves original source
reconstruction, complete lifting of in-range spans and
agreement with UTF-8 byte positions. A line-local slice has
the same original and normalized contents. The replay checks
six inputs with their recorded parser views, and Lean rejects
an unlifted range in the multibyte CRLF fixture.

```sh
lake build Rbs.LineEndings
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_line_endings.rb
bundle exec ruby test/method/type_argument_line_endings.rb
```

Use `--lean` on the probe to print the replay.

### Lifting a CRLF annotation through method checking

[The checker replay](script/type_argument_line_check.rb) runs
stock LF, stock CRLF and a lifted CRLF view of four variants of
the installed `RBS::Buffer#lines`. The lifted view supplies the
corrected source metadata to Steep's existing type checking
service and retains the original buffer and Ruby bytes. Each
fixture has one type comment and no other source mappings.

The opening-line comment on map is read in LF and in the
lifted CRLF view. On the narrower block with a fallback Integer,
both views report `Ruby::BlockBodyTypeMismatch` at the block.
Stock CRLF instead reports `Ruby::MethodBodyTypeMismatch` at
the enclosing body. A closing-line comment stays detached
under all three views. When the line arrangement gives the
comment to the outer keep call, the lifted view restores
that argument and the two original diagnostic locations.
CRuby keeps its result for each pair of line endings.

The Lean replay compares the attached calls, keyed argument
reads and diagnostic locations and codes. It matches the lifted
view to LF, and rejects using the stock CRLF evidence in place
of the lifted view on the narrower block.

```sh
lake build Rbs.LineEndings Rbs.TypeArgumentPairs
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_line_check.rb
bundle exec ruby test/method/type_argument_line_check.rb
```

Use `--lean` on the probe to print the replay.

### Lifting multiple annotations without conflating shared reads

[The inventory probe](script/type_argument_line_inventory.rb)
keeps four inline comments in the same Buffer client. Three
type application comments supply four reads. Two calls to
`keep` share one comment, and their literal roles identify
the distinct receiving calls independently of the comment.
The probe observes the active call frame to distinguish these
reads and compares the ordered two-argument vectors.

The fourth comment asserts `Array[String | Integer]` on the
result expression. In LF and in the lifted CRLF checker view,
the underlying local read has type `Array[String]`. The
asserted result has the wider type and Steep reports the
same method body diagnostic at the same location. Stock
CRLF drops the explicit reads and the value assertion.
CRuby returns the same lines and range-error path.

A partial projection skips only the application on
`keep(items)`. This retains the diagnostic and the value
assertion but loses that call's explicit vector. The Lean
replay checks the lifted ranges, the call pairings and the
value assertion. It finds the missing vector and rejects
reordering an observed vector or erasing the value assertion.

```sh
lake build Rbs.LineEndings Rbs.TypeArgumentPairs
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_line_inventory.rb
bundle exec ruby test/method/type_argument_line_inventory.rb
```

Use `--lean` on the probe to print the replay.

### The value type after extracting an asserted argument

[The extraction probe](script/extract_assertion.rb) replays the
Ruby written by Tydy commits `ceeefd2` and `b483f99` after
extracting the literal in `[1] #: Array[String | Integer]` to
`saved`. Both versions report a checked edit. The first places
the assertion on the local read passed to consume. The second
keeps it on the extracted producer in the assignment.

The selected consume method type, default diagnostics and
CRuby result agree. The earlier output infers `Array[Integer]`
for the array literal and the local. The corrected output
preserves `Array[String | Integer]` at the producer and on
the local read. The replay observes the assertion itself and
its operand separately.

A control adds the same `saved << 'tea'` to each extracted
source. Both checkers reject the earlier local's append and
accept the corrected local's append. Both Ruby results are
`[1, "tea"]`, which RBS::Test accepts under the union element
type and rejects under the Integer element type.

[AssertionWrite](Rbs/AssertionWrite.lean) reuses the shared
array update model to prove that the appended sample conforms
to the maintained union type and violates the narrowed type.
The replay checks the observed roles and producer types and
rejects substituting the widened type for the earlier producer.

```sh
lake build Rbs.AssertionWrite
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/extract_assertion.rb
bundle exec ruby test/method/extract_assertion.rb
```

Use `--lean` on the probe to print the replay.

## Preserving the line of a transported source position

An unchanged suffix can keep its selector bytes while shifting its
source line. `Rbs.EditTransport` counts LF bytes before the position.
Within the unchanged suffix, the line stays the same exactly when
the removed and inserted text contain equal LF counts. An unchanged
prefix keeps its original line.

The Lean examples use a UTF-8 prefix, one CRLF-to-LF replacement
and one inserted LF. The first preserves the line while changing
the byte offset. The second preserves the selector bytes while
changing the line. A refactoring client still needs independent
evidence that the positions identify the same Ruby operation.

### Expected types and empty arrays in extract-local

[The contextual extraction probe](script/extract_context.rb)
replays three candidates emitted by Tydy `91682e1`. At the
original site, the String-array consumer gives a direct
`[]` the element type String. In the proposed local assignment,
the same literal has an untyped element. Both checkers report
`Ruby::UnannotatedEmptyCollection` and Tydy restores the
original file.

Putting the array inside `id([])` leaves the element untyped
in both versions. With a nonempty String literal array, both
versions retain the concrete element type. The consumer
signature and Ruby result agree across each pair of source
versions.

[EmptyContext](Rbs/EmptyContext.lean) proves that the empty
array fits every projected element domain. The observed empty
array passes RBS::Test for String and Integer. The nonempty
String control distinguishes them. The Lean replay represents
the unknown element separately and rejects a fabricated
retained context for the direct empty array.

```sh
lake build Rbs.EmptyContext
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/extract_context.rb
bundle exec ruby test/method/extract_context.rb
```

Use `--lean` on the probe to print the replay.

`sourceLine_transport_delta` computes the change at each transported
position. A prefix contributes zero. A suffix adds the inserted LF
count and subtracts the removed count. These equations can be chained
when one replacement's output bytes are the next one's input bytes.

The two-replacement test balances the total number of line breaks.
It preserves an observation in the final suffix and shifts one
between the edits. The client checks each observed position against
the sequence of replacements that reaches it.

### Explicit Array arguments in a nested identity call

[The explicit context probe](script/explicit_context.rb) replays
three outputs captured from Tydy `e45893a`. It compares the
nested literal in `id([])` before and after extraction, with
a bare call or an explicit Array type argument. It identifies
id independently of its source line and reads the selected
`[A] (A) -> A` declaration and instantiated contract from
Steep.

With the explicit `Array[String]`, String remains the element
type of the nested literal. The instantiated id takes and
returns `Array[String]`. The bare call and a deliberately
detached comment both leave the nested element untyped. The
detached control retains the original default diagnostics.
With `Array[Integer]`, id takes and returns that type, and
both checkers retain the preexisting mismatch at the
String-array consumer.

CRuby returns an empty array in all these cases. RBS::Test
accepts the observed value under both element signatures.
[IdContext](Rbs/IdContext.lean) proves that in the modeled
identity specialization the explicit Array argument supplies
both positions of the selected contract. The replay compares
the actual argument vectors, the selected parameter and result,
and the literal's inferred type.

```sh
lake build Rbs.IdContext
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/explicit_context.rb
bundle exec ruby test/method/explicit_context.rb
```

Use `--lean` on the probe to print the replay.

### A nested generic call can interrupt contextual typing

[The nested context probe](script/nested_context.rb) checks a
String-array consumer around `id(wrap([]))`. The model
tracks the distinct id and wrap sites and the literal nested
inside wrap. Steep supplies the selected method contracts,
and Prism identifies the selectors independently.

An explicit outer `Array[String]` gives id that argument
and result. The inner wrap and the literal still have an
untyped element. When wrap receives an explicit
`Array[String]`, its literal gains the String element.
Adding that inner argument to the outer-only case leaves the
selected outer contract unchanged. In the bare nonempty
control, the String value establishes the element type.

With an inner explicit Integer array and an outer explicit
String array, Steep reads both applications and records an
error rather than a selected id contract. Both checkers
report the argument mismatch. The bare outer call retains a
selected untyped contract, so the probe records these two
outcomes separately. The outer consumer contract remains
the same, and CRuby returns the same empty array across the
empty controls.

[NestedContext](Rbs/NestedContext.lean) projects the observed
outer selection for concrete String and Integer elements
and an unknown inner element. The replay checks the argument
vectors and producer types, and rejects a fabricated String
element in the outer-only case.

```sh
lake build Rbs.NestedContext
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/nested_context.rb
bundle exec ruby test/method/nested_context.rb
```

Use `--lean` on the probe to print the replay.

### Equal result types can hide different String indexing overloads

[The indexing probe](script/index_overload.rb) revisits the
installed `RBS::Buffer#lines`. It keeps the Ruby source and
explicit map argument unchanged while varying the signature
of the ranges dependency. Prism identifies the indexing
call and the Steep trace supplies its selected declaration
from the installed String core signature.

With `Range[Integer]` elements, the indexing call selects
the range clause. With Integer elements, it selects the
index clause. Both return `String?` at the indexing site.
The outer map retains its String argument and `Array[String]`
result. Both checkers give the same default diagnostics and
CRuby returns the same lines. Isolated CRuby calls show
that indexing and slicing can return different text even
though both results fit `String?`.

The mixed Integer-or-Range declaration fits the observed
dependency results in RBS::Test. Steep reports four candidate
clauses and selects none for the mixed argument. The indexing
expression becomes untyped and both checkers report
`Ruby::UnresolvedOverloading`. The enclosing map still
has the same explicit argument and result type.

[IndexOverload](Rbs/IndexOverload.lean) projects the one-argument
clauses. It proves that a selected clause covers the whole
observed argument domain, that a mixed domain has no selected
single-kind clause, and that distinct selections can share an
expression result. The replay compares the actual declaration
identities and rejects a result-preserving substitution.

```sh
lake build Rbs.IndexOverload
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/index_overload.rb
bundle exec ruby test/method/index_overload.rb
```

Use `--lean` on the probe to print the replay.

### String indexing overloads across a real extraction

[The extraction replay](script/index_extraction.rb) uses the
file written by Tydy `e6d4bb2` when it extracts the range
argument in `"tea"[0...2]` into a local. The original and
extracted calls choose the same range declaration, have type
`String?`, and return `"te"` in CRuby.

Prism reports the full bracketed expression as the selector
location. The argument replacement crosses that interval.
The opening and closing bracket tokens each survive. The
replay transports both through the argument replacement and
assignment insertion, checking that the first edit's output
is the second edit's input.

A contrasting source changes only the assignment from
`0...2` to `0`. The bracket tokens still identify the
same call, both checkers give no default diagnostics, and
the expression still has type `String?`. Steep instead
selects the index declaration and CRuby returns `"t"`.

[IndexExtraction](Rbs/IndexExtraction.lean) projects the
observed bounded indexing and slicing on an ASCII string.
The replay compares the actual declarations and argument
values, applies the byte transport, and rejects a stale
bracket position or reused range selection after the
argument changes.

```sh
lake build Rbs.IndexExtraction Rbs.IndexOverload Rbs.EditTransport
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/index_extraction.rb
bundle exec ruby test/method/index_extraction.rb
```

Use `--lean` on the probe to print the replay.

### Receiver evaluation can affect an extracted index

[The order replay](script/index_order.rb) uses concrete
Tydy `e6d4bb2` evaluations of two extractions. Tydy refuses
to extract `offset()` in `receiver()[offset()]`, where the
receiver runs before the selected operand. The original
file is preserved. With a literal String receiver, Tydy
writes the extracted local.

The original receiver records an event. The offset helper
chooses its slice length based on whether that event
already occurred, then records its own event. The original
returns `"te"` with the receiver event first. Forcing the
refused extraction runs offset first, reverses the events
and returns `"t"`. The literal control returns `"t"` and
records only offset both before and after extraction.

All four sources select the same core range clause and
`String?` result. Both checker views give no default
diagnostics. [IndexOrder](Rbs/IndexOrder.lean) models the
two helpers and reuses the bounded String slicing projection.
It proves the exact observed event and value differences
for the effectful receiver and equality for the literal
receiver for every initial trace in the model. The replay
rejects attributing the original events and result to the
forced candidate.

```sh
lake build Rbs.IndexOrder Rbs.IndexOverload
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/index_order.rb
bundle exec ruby test/method/index_order.rb
```

Use `--lean` on the probe to print the replay.

### A failing predecessor must skip an extracted operand

[The exception replay](script/index_exception.rb) uses concrete
Tydy `769f555` evaluations of extracting `offset()` from an
indexing expression. Tydy refuses `receiver()[offset()]` when
the preceding receiver call runs first, keeping the original
file unchanged. On the literal String control `"tea"[offset()]`,
Tydy writes `saved = offset()` before `"tea"[saved]` and reports
a checked edit.

The failing receiver records `:receiver` and raises
`RuntimeError` (`"missing receiver"`). In the original code,
`offset()` never runs and CRuby records only `[:receiver]`.
Forcing the refused extraction runs `offset()` first, records
`[:offset, :receiver]`, and then raises the same `RuntimeError`
with the same message. The literal control returns `"t"` with
`[:offset]` both before and after extraction.

Scarp's `check --format=json --calls` types all four indexing
calls as `::String#[]`, with argument `::Range[::Integer]` and
result `(::String | nil)`, and reports no diagnostics. That
argument is the range clause
`(::range[::int?] range) -> ::String?` at line 1417 of the core
signature Scarp loaded. Scarp's call record names the method.
The clause is the only `String#[]` overload in that file whose
parameter is a range.
[IndexException](Rbs/IndexException.lean) states the general
two-step evaluation premise: when the predecessor is pure and
non-failing for every state, extraction preserves the outcome,
exception and trace (`pure_predecessor_preserves`). When the
predecessor raises, the original expression skips the operand
(`failing_predecessor_skips_operand`), and if the operand raises
a distinct error, extraction changes the raised exception itself
(`failing_predecessor_changes_error`). On the concrete Tray
projection, Lean proves that the literal control preserves every
trace (`literal_preserves`), while the failing receiver keeps
the same exception (`failing_same_outcome`) yet always produces
a different event trace (`failing_events_differ`,
`failing_differs`). The replay rejects a fabricated forced
observation that keeps `RuntimeError` but drops the preceding
`:offset` event.

```sh
lake build Rbs.IndexException Rbs.IndexOverload
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/index_exception.rb
bundle exec ruby test/method/index_exception.rb
```

Use `--lean` on the probe to print the replay.

### A nil receiver must skip an extracted argument

[The safe-navigation replay](script/safe_skip.rb) uses Tydy's
extract-local on `item&.fetch(...)`. Tydy refuses `key()`, which
records `:key` and returns `:tea`, and writes `saved = :tea`
before `item&.fetch(saved)`.

With a nil receiver the original returns nil and records `[]`.
Forcing the refused extraction still returns nil and records
`[:key]`. With `{ tea: "cup" }` both versions return `"cup"` and
record `[:key]`. The symbol returns `"cup"` or nil and records
`[]` before and after the write.

Scarp's `check --format=json --calls`, from the checkout
`f0960e1` and from scarp 0.1.0, reports no diagnostics. Each
`fetch` is typed as `::Hash#fetch` with result `(::String | nil)`.
The argument type is `::Symbol` for `key()` and for the saved
symbol, and `::Hash::_Key` for the literal `:tea`. The only
`Hash#fetch` clause with one key and no block is
`(::Hash::_Key key) -> V` at line 1180 of the core Scarp loaded.
[SafeSkip](Rbs/SafeSkip.lean) proves that this symbol argument
is quiet on nil (`symbol_is_quiet`) and that hoisting it
preserves the result and trace for every receiver and trace
(`symbol_preserves`, from `eager_iff`). A nil receiver skips
`key` (`absent_skips`). The hoist runs it (`forced_absent`,
`absent_events_differ`, `effect_not_quiet`). A present receiver
preserves the effectful argument (`present_effect_preserves`).
The replay rejects a forced observation that keeps nil and
drops `:key`.

The purity premise is shown for this symbol helper, not derived
from `safe_symbol_argument?`. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.SafeSkip
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/safe_skip.rb
bundle exec ruby test/method/safe_skip.rb
```

Use `--lean` on the probe to print the replay.

### Short-circuit operands

[The short-circuit replay](script/short_circuit.rb) uses
`flag && item.fetch(...)` and `flag || item.fetch(...)`.
Tydy refuses both `key()`, which records `:key` and returns
`:tea`, and the symbol `:tea`. It writes `saved = :tea` before
`item.fetch(saved)` when that fetch is the whole method body.

A false `&&` returns false and records `[]`. Forcing the
effectful hoist still returns false and records `[:key]`.
A true `&&` returns `"cup"` and records `[:key]` either way.
A true `||` returns true and records `[]`, and the hoist
records `[:key]`. A false `||` returns `"cup"` and records
`[:key]` either way. Forcing the pure hoist keeps every one of
those results and records no events.

Scarp's `check --format=json --calls` reports no diagnostics.
Each `fetch` is typed as `::Hash#fetch` with result `::String`
and receiver `::Hash[::Symbol, ::String]`. The argument type is
`::Symbol` for `key()` and for a saved symbol, and
`::Hash::_Key` for the literal `:tea`. The only `Hash#fetch`
clause with one key and no block is
`(::Hash::_Key key) -> V` at line 1180 of the core Scarp loaded.
[ShortCircuit](Rbs/ShortCircuit.lean) proves that a false left
side of `&&` skips the right operand (`and_false_skips`) and
that hoisting an effectful right runs it (`and_false_hoisted`,
`and_false_differs`). A true left side of `||` does the same
(`or_true_skips`, `or_true_hoisted`, `or_true_differs`). The
path that evaluates the operand preserves the effect
(`and_true_effect`, `or_false_effect`). A pure right operand
is preserved for both operators and both flags
(`pure_preserves`). The replay rejects a false `&&` that keeps
false and drops `:key`.

`pure_preserves` is this symbol helper, which appends nothing.
It is not derived from the syntax of a symbol. The left flag is
an already computed boolean. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.ShortCircuit
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/short_circuit.rb
bundle exec ruby test/method/short_circuit.rb
```

Use `--lean` on the probe to print the replay.

### A block that runs once per element

[The block replay](script/block_repeat.rb) compares `key()`
inside `items.map` with `key()` once before the block.
Tydy `inline-local` refuses the outside assignment, because
the read is in the block and the value runs code. It writes
`item.fetch(:tea)` when `saved = :tea` is read once in the
next statement. `extract-local` of `key()` on its own line
inside the block writes the assignment there, so the call
still runs once per element.

One element returns `["cup"]` and records `[:key]` for both
forms. Two elements return `["cup", "cup"]`. The inside form
records `[:key, :key]` and the outside form records `[:key]`.
A symbol inside the block and a symbol computed once before
it record no events for one element or two. The single
`item.fetch(:tea)` returns `"cup"` and records nothing,
before and after the inline.

Scarp's `check --format=json --calls` reports no diagnostics.
`map` is typed as `::Array#map` with result `::Array[::String]`.
That is the block clause
`[T] () { (E item) -> T } -> ::Array[T]` at line 1288.
Each `fetch` is `::Hash#fetch` returning `::String`, the
single-key clause `(::Hash::_Key key) -> V` at line 1180.
[BlockRepeat](Rbs/BlockRepeat.lean) proves the repeated trace
has one event per element (`repeated_length`, `two_events`).
One element agrees with computing `key()` once (`one_agrees`).
Two elements keep the same values (`two_values`) and not the
same events (`two_differs`). A pure value has an empty trace
for every count (`pure_preserves`). The replay rejects two
cups that keep only one `:key` (`drop_one_fails`).

`repeated_length` counts events the body itself appends. It
does not derive that count from Prism or from how many times
a method yields. The pure trace is this symbol helper.
Method redefinition and asynchronous exceptions are outside
the proof.

```sh
lake build Rbs.BlockRepeat
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/block_repeat.rb
bundle exec ruby test/method/block_repeat.rb
```

Use `--lean` on the probe to print the replay.

### An iteration that uses next

[The next replay](script/next_skip.rb) compares `key()` after
`next` with `key()` before it. Tydy `extract-local` writes
`saved = key()` still after `next`. `inline-local` refuses
`saved = key()` when `next` sits between the assignment and
the read. It writes `item.fetch(:tea)` when `saved = :tea` is
the next statement, so `next` cannot skip that read.

A nil element returns `[""]`. With `key()` after `next` the
trace is empty. With `key()` before `next` the trace is
`[:key]`. A present hash returns `["cup"]` and records
`[:key]` either way. A symbol after `next` returns `[""]` on
the skipped iteration and `["cup"]` on the completed one, and
records nothing. The single `item.fetch(:tea)` returns
`"cup"` and records nothing, before and after the inline.

Scarp's `check --format=json --calls` reports no diagnostics,
from the checkout `f0960e1` and from scarp 0.1.0.
`map` is typed as `::Array#map` with result
`::Array[::String]`. That is the block clause
`[T] () { (E item) -> T } -> ::Array[T]` at line 1288.
Each `fetch` is `::Hash#fetch` returning `::String`, the
single-key clause `(::Hash::_Key key) -> V` at line 1180.
A literal `:tea` prints as `::Hash::_Key`. `key()` and a
saved local print as `::Symbol`. `key` itself is
`::Tray#key` returning `::Symbol`.
[NextSkip](Rbs/NextSkip.lean) proves the skipped iteration
has an empty trace (`skip_quiet`) and the completed one
records `:key` (`run_effect`). Moving the effect before
`next` keeps the empty result and adds the event
(`skip_hoist`, `skip_differs`). The completed iteration
agrees (`run_same`). A symbol has an empty trace on both
iterations (`pure_preserves`). The replay rejects a skipped
`[""]` that adds `:key` (`added_event_fails`).

`skip_quiet` is this iteration's sample. It does not derive
the skip from a Prism `NextNode`. An `ensure` after `next`
still runs, and this proof has none. The pure trace is this
symbol helper. Method redefinition and asynchronous
exceptions are outside the proof.

```sh
lake build Rbs.NextSkip
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/next_skip.rb
bundle exec ruby test/method/next_skip.rb
```

Use `--lean` on the probe to print the replay.

### A call inventory for an extract and an inline

[The inventory replay](script/type_argument_inventory.rb) reads
the calls in the source Tydy writes for `extract-local` of
`pick()` and for the `inline-local` that restores it. Each
program's calls are `use` and `pick`. A `# $` comment on a
call is that call's explicit type arguments. The comment
after a finished call belongs to the call that ends
immediately before it. A comment still inside the arguments
belongs to the call whose selector shares that line.

The original and the extracted program both record `Symbol`
on `use` and `String` on `pick`. The inline restores the
original bytes, so the same pairs come back. A one-line
`use(pick()) # $ String` records `String` on `use` and no
explicit arguments on `pick`. CRuby returns `"tea"` and
records `[:pick, :use]` for all three sources.

Scarp's `check --format=json --calls` reports no diagnostics,
from the checkout `f0960e1` and from scarp 0.1.0. `pick` is
`::Tray#pick` returning `::Symbol`. `use` is `::Tray#use`
with argument `::Symbol` and result `untyped`. That argument
is the value's type. The explicit application is not in the
call JSON. The inventory uses the comment's type names.
[TypeArgumentInventory](Rbs/TypeArgumentInventory.lean) proves
that preservation is the links being exactly the calls and
the arguments agreeing (`preserved_iff`). A bijection names
every call (`bijection_complete`). A call the program makes
and the pairing omits is coverage (`dropped_call`,
`dropped_pick`). Writing the omitted `pick` onto the program
that still has `String` is a difference (`reused_pick`).
The same links do not cover a program that makes `keep`
(`other_program`). Naming `use` twice is not a
correspondence (`crossed_identities`).

The calls in this fixture are the method names, and each name
occurs once. The proof does not read Prism and does not
resolve the comment to a type Scarp selected. Two calls of
one method are outside it. Method redefinition and
asynchronous exceptions are outside it.

```sh
lake build Rbs.TypeArgumentInventory rbs-check
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_inventory.rb
bundle exec ruby test/method/type_argument_inventory.rb
```

Use `--lean` on the probe to print the replay.

### Two pick calls distinguished by a role

[The role replay](script/type_argument_role.rb) reads two
`pick` calls. `pick(:outer)` carries `# $ Symbol`.
`pick(:inner)` carries `# $ String`. The symbol is the site.
Tydy `extract-local` of `pick(:inner)` writes
`saved = pick(:inner) # $ String` and leaves the `Symbol`
comment on `pick(:outer)`. `inline-local` restores the
original bytes. Both programs record the same two arguments.

CRuby returns `"inner"` and records `[:inner, :outer]`
before the extract, after it, and when `inner`'s comment is
changed to `Symbol`. That copy keeps both calls and both
results. It gives `inner` the arguments that belonged to
`outer`.

Scarp's `check --format=json --calls` reports no diagnostics,
from the checkout `f0960e1` and from scarp 0.1.0. Both calls
are `::Tray#pick` returning `::Symbol`. One has argument
types `::Symbol` and `::Symbol`. The other has `::Symbol`.
The role symbol and the explicit application are not in the
call JSON. The inventory uses the role and the comment's
type names.
[TypeArgumentRole](Rbs/TypeArgumentRole.lean) proves a
repeated method name is not two sites (`duplicate_method`).
A pairing whose names are all that method drops a role that
is not the method (`method_name_drops_role`,
`method_name_only`). The role links preserve the round trip
(`roles_preserved`). Copying `Symbol` onto `inner` is a
difference at `inner` (`copied_arguments`).

The roles in this fixture are different symbols. The proof
does not read the symbol from Prism and does not resolve the
comment to a type Scarp selected. A repeated role is outside
it. Method redefinition and asynchronous exceptions are
outside it.

```sh
lake build Rbs.TypeArgumentRole rbs-check
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_role.rb
bundle exec ruby test/method/type_argument_role.rb
```

Use `--lean` on the probe to print the replay.

### Two pick(:same) calls at different places

[The place replay](script/type_argument_place.rb) reads two
`pick(:same)` calls. The selector at offset 229 carries
`# $ String`. The selector at offset 262 carries
`# $ Symbol`. Tydy `extract-local` of the first call
replaces it with `saved` and inserts
`saved = pick(:same) # $ String` above `use`. The new
selector is at 226, still with `String`. The other selector
moves to 280, still with `Symbol`, and its four bytes stay
`pick`. Transport of offset 262 across the two edits is 245
and then 280. Transport of offset 229 is refused, because
that span is inside the removed text.

CRuby returns `"same"` and records `[:same, :used, :same]`
before the extract, after it, and when the two comments are
exchanged. The exchange keeps both calls and both results.
It gives the selector at 229 the arguments that belonged at
262.

Scarp's `check --format=json --calls` reports no diagnostics,
from the checkout `f0960e1` and from scarp 0.1.0. Both calls
are `::Tray#pick` returning `::Symbol`, with one argument of
type `::Symbol`. The place and the explicit application are
not in the call JSON. The inventory uses the selector offset
and the comment's type names.
[TypeArgumentPlace](Rbs/TypeArgumentPlace.lean) proves a
repeated place is not two sites (`duplicate_place`). A
pairing that names only one selector drops the other
(`one_site_drops`, `one_selector`). The links from 229 to
226 and from 262 to 280 preserve the arguments
(`places_preserved`). Exchanging the arguments is a
difference at the first selector (`exchanged_arguments`).
`transport_preserves_bytes` keeps the retained selector.
`transport_rejects_crossing` is why 229 does not move.

The offsets are the ones measured for this file. The proof
does not read them from Prism and does not resolve the
comment to a type Scarp selected. The retained bytes are
unchanged, and the moved call's text is the removed span
copied back. A selector the edit rewrites is outside the
proof. Method redefinition and asynchronous exceptions are
outside it.

```sh
lake build Rbs.TypeArgumentPlace Rbs.EditTransport rbs-check
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_place.rb
bundle exec ruby test/method/type_argument_place.rb
```

Use `--lean` on the probe to print the replay.

### A selector the extract renames

[The spelling replay](script/type_argument_spelling.rb) runs
the two edits of `extract-local` on `pick(:same) # $ String`.
The first edit replaces that call with `saved`. At offset
229 the four bytes `pick` become the five bytes `saved`.
The second edit inserts `saved = pick(:same) # $ String`
above `use`. The selector at 226 is `pick`. The use of the
local at 264 is `saved`.

CRuby returns `"same"` and records `[:same, :used, :same]`
before and after the extract. The comment on the moved call
stays `String`. Scarp's `check --format=json --calls` reports
no diagnostics, from the checkout `f0960e1` and from scarp
0.1.0. Both remaining `pick` calls are `::Tray#pick`
returning `::Symbol`, with one argument of type `::Symbol`.
The call JSON does not say that the use site changed from
`pick` to `saved`.
[TypeArgumentSpelling](Rbs/TypeArgumentSpelling.lean) proves
that different selector bytes are not preservation when the
type arguments match (`different_slice`, `pick_to_saved`).
The same bytes with the same arguments are preserved
(`same_slice`, `pick_kept`).

The proof compares the byte lists it is given. It does not
find the selector in Prism and does not read Scarp's return
type. The slices here are `pick` and `saved` in this file.
Method redefinition and asynchronous exceptions are outside
the proof.

```sh
lake build Rbs.TypeArgumentSpelling Rbs.EditTransport
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_spelling.rb
bundle exec ruby test/method/type_argument_spelling.rb
```

Use `--lean` on the probe to print the replay.

### The comment text and Scarp's return type

[The comment replay](script/type_argument_comment.rb) reads
the extract of `pick(:same) # $ String`. The comment list is
`String` then `Symbol` before the extract and after it.
Scarp's `check --format=json --calls` reports no diagnostics,
from the checkout `f0960e1` and from scarp 0.1.0. Both `pick`
calls are `::Tray#pick` returning `::Symbol`. CRuby returns
`"same"` and records `[:same, :used, :same]` on both sides.

The comment `String` and the printed return `::Symbol` are
different strings. An inventory that keeps the result
`"same"` and writes `String` where Scarp printed `::Symbol`
is not the measurement. Neither is an inventory that writes
`::Symbol` where the comment says `String`.
[TypeArgumentComment](Rbs/TypeArgumentComment.lean) proves
the strings differ (`comment_ne_reported`). Storing the
comment as the return is rejected
(`stored_comment_as_return`, `comment_stored_as_return`).
Storing the return as the comment is rejected
(`stored_return_as_comment`, `return_stored_as_comment`).
The measured triple is kept (`measured_kept`).

The proof compares the three strings it is given. It does
not parse the comment from the file and does not read
Scarp's JSON. It does not say which part of the signature
the comment instantiates. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.TypeArgumentComment
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_comment.rb
bundle exec ruby test/method/type_argument_comment.rb
```

Use `--lean` on the probe to print the replay.

### The argument type is the role

[The argument replay](script/type_argument_argument.rb) reads
the extract of `pick(:same) # $ String`. The comment list is
`String` then `Symbol` before and after. Scarp's
`check --format=json --calls` reports no diagnostics, from
the checkout `f0960e1` and from scarp 0.1.0. Each `pick` has
one argument of type `::Symbol` and returns `::Symbol`.
CRuby returns `"same"` and records `[:same, :used, :same]`
on both sides. That `"same"` is the role symbol that was
passed.

The comment `String` is not the argument type `::Symbol`.
An inventory that keeps the role value `"same"` and the
return `::Symbol`, and writes `String` as the argument type,
is not the measurement. Neither is an inventory that writes
`::Symbol` where the comment says `String`.
[TypeArgumentArgument](Rbs/TypeArgumentArgument.lean) proves
the strings differ (`comment_ne_argument`). Storing the
comment as the argument type is rejected
(`stored_comment_as_argument`, `comment_stored_as_argument`).
Storing the argument type as the comment is rejected
(`stored_argument_as_comment`, `argument_stored_as_comment`).
The measured four strings are kept (`measured_kept`).

The proof compares the four strings it is given. It does not
parse the comment and does not read Scarp's JSON. It does
not derive that the signature's type parameter is absent
from the argument and the return. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.TypeArgumentArgument
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_argument.rb
bundle exec ruby test/method/type_argument_argument.rb
```

Use `--lean` on the probe to print the replay.

### A comment exchange that cannot move the printed types

[The occurrence replay](script/type_argument_occurrence.rb)
compares three sources for
`[T] (Symbol, ?Symbol?) -> Symbol`. The original comments are
`String` then `Symbol`. The extract keeps that order. The
exchange is `Symbol` then `String`.
[TypeArgumentOccurrence](Rbs/TypeArgumentOccurrence.lean)
models the signature as a parameter `T`, arguments `Symbol`
and optional `Symbol`, and return `Symbol`. Substituting any
comment for `T` leaves an argument and the return unchanged
(`subst_absent`, `arguments_ignore_comment`,
`return_ignores_comment`). Exchanging two comments therefore
leaves them unchanged (`exchange_keeps_arguments`,
`exchange_keeps_return`).

Scarp's `check --format=json --calls` reports no diagnostics,
from the checkout `f0960e1` and from scarp 0.1.0. Each `pick`
has one argument `::Symbol` and returns `::Symbol` on all
three sources. CRuby returns `"same"` and records
`[:same, :used, :same]` on all three. An inventory that keeps
that role value and changes the printed argument or the
printed return is rejected (`changed_argument`,
`changed_return`). The measured printed types are kept
(`printed_kept`).

`subst_absent` is this three-constructor model, not a parser
of RBS, and it does not derive Scarp's printer. The printed
types are the ones measured here. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.TypeArgumentOccurrence
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_occurrence.rb
bundle exec ruby test/method/type_argument_occurrence.rb
```

Use `--lean` on the probe to print the replay.

### A return that follows the comment

[The instantiation replay](script/type_argument_instantiation.rb)
runs `[T] (Symbol) -> T` with the comments `String` and
`Symbol`. The body returns the role.
[TypeArgumentInstantiation](Rbs/TypeArgumentInstantiation.lean)
models the return as the parameter `T` and the argument as
`Symbol`. Substituting a comment for `T` makes the return
that comment (`return_follows_comment`) and leaves the
argument (`argument_ignores_comment`). Different comments
have different returns (`comments_split_return`).

Scarp's `check --format=json --calls` reports
`Ruby::MethodBodyTypeMismatch` for both comments, from the
checkout `f0960e1` and from scarp 0.1.0. The message says
the body has type `::Symbol` because the method is declared
as `T`. The call with `String` returns `::String`. The call
with `Symbol` returns `::Symbol`. The argument is `::Symbol`
either way. CRuby returns `"same"` and records `[:same]`
for both. Keeping one of those returns for the other
comment, while the role value stays `"same"`, is rejected
(`kept_other_return`, `string_not_symbol`,
`symbol_not_string`).

The substitution is this model of the signature, not a
parser of RBS, and it does not derive the body diagnostic.
The printed returns and the message are the ones measured
here. Method redefinition and asynchronous exceptions are
outside the proof.

```sh
lake build Rbs.TypeArgumentInstantiation
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_instantiation.rb
bundle exec ruby test/method/type_argument_instantiation.rb
```

Use `--lean` on the probe to print the replay.

### The mismatch message is not the call return

[The mismatch replay](script/type_argument_mismatch.rb) runs
`[T] (Symbol) -> T` with the comments `String` and `Symbol`.
Both report `Ruby::MethodBodyTypeMismatch` with one message:

```
Cannot allow method body have type `::Symbol` because declared as type `T`
  ::Symbol <: T
```

The message names the body `::Symbol` and the declaration `T`.
It does not name `::String`. The `String` call returns
`::String`. The `Symbol` call returns `::Symbol`, the same
text the message uses for the body. The argument is
`::Symbol` either way. CRuby returns `"same"` and records
`[:same]` for both. The checkout `f0960e1` and scarp 0.1.0
agree.
[TypeArgumentMismatch](Rbs/TypeArgumentMismatch.lean) proves
the declaration is the parameter (`declared_is_parameter`)
and the body matches only the `Symbol` return
(`body_matches_symbol_return`, `body_is_not_string_return`).
One message cannot be both printed returns
(`one_message_two_returns`). Reading the body as the
`String` call's return, while the role stays `"same"`, is
rejected (`reading_body_as_return`,
`string_call_is_not_the_body`). The `Symbol` call matches
the body (`symbol_call_matches_the_body`).

The fields are parsed from this message. The proof does not
read Scarp's JSON and does not locate the diagnostic.
Method redefinition and asynchronous exceptions are outside
the proof.

```sh
lake build Rbs.TypeArgumentMismatch
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/type_argument_mismatch.rb
bundle exec ruby test/method/type_argument_mismatch.rb
```

Use `--lean` on the probe to print the replay.

### The mismatch sits on the method name

[The place replay](script/mismatch_place.rb) runs both
comments. Scarp's columns are zero-based, and the end
column is exclusive. Line 6, columns 6 to 10, is `pick` in
`def pick`. Line 11, columns 4 to 15, is the call
`pick(:same)`. Both comments report
`Ruby::MethodBodyTypeMismatch` on that definition span,
with context method `pick`. The `String` call returns
`::String` and the `Symbol` call returns `::Symbol`. CRuby
returns `:same` and records `[:same]` for both. The
checkout `f0960e1` and scarp 0.1.0 agree.
[MismatchPlace](Rbs/MismatchPlace.lean) rejects an inventory
that gives the mismatch the call's range while the role
stays `"same"` (`placed_on_call`, `distinct_place`). Naming
the definition span is the diagnostic (`marked_definition`).
The spans are on different lines (`different_lines`). A
changed role is reported first (`role_first`).

The numbers are the ones measured for this file. The proof
does not read them from the bytes. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.MismatchPlace
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
bundle exec ruby script/mismatch_place.rb /tmp/mismatch-place.lean
bundle exec ruby test/method/mismatch_place.rb
```

### A blank line moves the mismatch

[The shift replay](script/mismatch_shift.rb) runs both
comments with and without one blank line above `def pick`.
The diagnostic moves from line 6 to line 7. Columns 6 to
10 still name `pick`. The call moves from line 11 to line
12, and its columns stay 4 to 15. `String` prints
`::String` and `Symbol` prints `::Symbol` on both layouts.
CRuby returns `:same` and records `[:same]` for each. The
checkout `f0960e1` and scarp 0.1.0 agree.
[MismatchShift](Rbs/MismatchShift.lean) keeps those printed
returns (`string_shifts`, `symbol_shifts`). Keeping line 6
after the insertion, while the role stays `"same"`, is
rejected (`stale_string`, `stale_line`). A line plus one is
a different line (`one_step`). The measured spans move by
one line and keep their columns (`line_moves`,
`columns_stay`). The call moves by the same step
(`call_moves`). A changed role is reported first
(`role_first`).

The numbers are the ones measured for this file. The proof
does not read them from the bytes. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.MismatchShift
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
bundle exec ruby script/mismatch_shift.rb /tmp/mismatch-shift.lean
bundle exec ruby test/method/mismatch_shift.rb
```

### A blank line below the method leaves the mismatch

[The gap replay](script/mismatch_gap.rb) runs both
comments with and without one blank line after `def pick`
and before the call. The diagnostic stays on line 6,
columns 6 to 10, which is `pick`. The call moves from
line 11 to line 12, and its columns stay 4 to 15.
`String` prints `::String` and `Symbol` prints `::Symbol`
with and without the gap. CRuby returns `:same` and
records `[:same]` for each. The checkout `f0960e1` and
scarp 0.1.0 agree.
[MismatchGap](Rbs/MismatchGap.lean) keeps the diagnostic
on the measured line (`diagnostic_stays`). Giving it line
7, while the role stays `"same"`, is rejected
(`reading_a_move`, `moved_line`). The call moves by one
(`call_moves`) and that line is not the diagnostic
(`not_the_call`). A changed role is reported first
(`role_first`).

The numbers are the ones measured for this file. The proof
does not read them from the bytes. Method redefinition and
asynchronous exceptions are outside the proof.

```sh
lake build Rbs.MismatchGap
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
bundle exec ruby script/mismatch_gap.rb /tmp/mismatch-gap.lean
bundle exec ruby test/method/mismatch_gap.rb
```

## Direct constant declaration locations

[Rbs.ConstantLocation](Rbs/ConstantLocation.lean) models a direct
constant lookup with inheritance disabled. A canonical owner and
constant name select one declaration from the supplied inventory.
Missing or competing definitions leave the location unresolved.

Definitions under other owners cannot change that selection.
When the uniquely selected source token is transported in the
same file and keeps its line, the observed file and line agree.
The examples move a same-named declaration in a different class,
then query that different owner as a control. The Ruby adapter
supplies the qualified owner, token range, and inventory of
possible definitions.
