# Ruby and RBS source experiments

[Project overview](../../README.md)

## Do two methods compute the same integer?

[The arithmetic checker](../../ARITHMETIC.md) compares the actual shop bodies.
Lean found `payable(0, tax: 1)`. CRuby confirmed that Invoice returns
1 and Estimate returns 0. Both results satisfy the same RBS.

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/arithmetic.rb Invoice#payable Estimate#payable "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

[Lean](../../Rbs/Arithmetic.lean) proves that agreement on five calls suffices
for every integer input in this fragment. It covers addition, integer
literals, the amount and a literal keyword fallback. The proof assumes
correct extraction and ordinary integer operations without effects.

[Payable.lean](../../test/Payable.lean) is a proof file for the actual
`extract-local` edit that saves `tax || 0` in `surcharge`.
[Recheck it with Lean](../../PROOF_FILES.md) or verify it against the source
and signature files. Changing the fallback to 1 passes Steep and Scarp
but changes `payable(0)` from 0 to 1.

## Can a nonnegative input return nil?

The signature of `Discount#price` permits nil. The [body analysis](../../PIECEWISE.md)
finds that exactly the negative inputs produce nil. Replacing `amount < 0`
with `amount <= 0` changes the result at zero from 0 to nil.

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/piecewise.rb Discount#price "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

[Lean](../../Rbs/Piecewise.lean) proves which input signs produce nil and
whether a nonnegative input always gives an Integer. This assumes the
analyzed implementation is called and integer operators behave normally.

## Does the guard work for subclasses?

The [caller](../../test/method/guarded/probe.rb) calls `price(n).bit_length`
after returning early on negative inputs. The [guard checker](../../PIECEWISE.md#does-the-caller-guard-cover-every-supplied-implementation)
finds that `Seasonal#price(0)` returns nil even though it has the same
signature as `Discount#price`. Returning early on `n <= 0` covers both.
[Lean](../../Rbs/GuardedPrice.lean) checks every integer for each supplied
implementation. This assumes the actual dispatch is among them.

After `saved = n` and `n = other`, [the same guard](../../PIECEWISE.md#which-value-did-the-guard-check)
still protects `price(saved)`. For the original shop method, `price(n)`
now fails the Integer requirement at `n = 0, other = -1`.
[Lean](../../Rbs/GuardedCopies.lean) traces the argument through local copies
and constructs the initial inputs for a failing call.

[The receiver can change too](../../PIECEWISE.md#which-receiver-reaches-the-call).
After `saved = discount` and `discount = replacement`, the same
`price(0)` call returns 0 on the saved receiver and nil on its
replacement. [Lean](../../Rbs/GuardedReceiver.lean) selects the group for the
original parameter behind each read. An omitted subclass can still
break the call. The replay checks that failure explicitly.

[Inherited methods](../../PIECEWISE.md#which-class-defines-an-inherited-method)
can fail on a class with no method body of its own. For a Holiday
receiver, the checker identifies `Seasonal#price(0)` as the call
returning nil. [Lean](../../Rbs/PriceLookup.lean) proves that every receiver
in the supplied subtree uses its nearest definition.

## Does the same inherited reader always have the same type?

In [RBS 4.2.0's own declarations](../../GENERIC_READERS.md), six classes
inherit `SingleEntry#name`. Five return `RBS::TypeName`. GlobalEntry
returns `Symbol`. [Lean](../../Rbs/GenericReader.lean) selects the argument
bound to the reader's type parameter. The replay checks both `name`
and `decl` against RBS::DefinitionBuilder and CRuby.

```sh
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby script/single_entry.rb
```

[Reordering the parameters](../../GENERIC_READERS.md#reordering-the-two-type-parameters)
requires updating the six subclasses. Skipping one changes both its
reader types. In a separate control with two identical arguments, both
edit histories produce the same bytes. [Lean](../../Rbs/ReaderSwap.lean)
distinguishes preserving these concrete types from preserving every
possible pair under the recorded operation.

[Recheck an actual pair of signatures](../../GENERIC_READERS.md#rechecking-files-and-proof-scope)
with `script/verify_reader_swap.rb`. It reports ambiguous orders when
only the files are available. Supplying an order record also checks the
specified operation for all type arguments. The [example proof](../../test/SingleEntryProof.lean)
can be replayed directly with Lean.

[The source check](../../GENERIC_READERS.md#checking-source-edits-one-site-at-a-time)
compares each edited pair and all surrounding text. Lean proves that
the reported options give exactly the same histories as enumerating
the permitted files. The verifier no longer needs to build each one.

## Which object reaches each reader?

[The SingleEntry constructor](../../ENTRY_CONSTRUCTION.md) accepts three
required keywords. Lean traces each value through its field assignments.
Changing only `@name = name` to `@name = decl` breaks the name reader
even on valid inputs. The replay checks input types, object identity
and result types separately for all six keyword orders.

Changing the assignment to use `decl` and declaring `name: D` together
makes the result match its new type while returning the wrong object.
The [combined check](../../ENTRY_CONSTRUCTION.md#when-a-type-check-misses-the-wrong-object)
traces the actual source keyword and its type argument. It reports
identity, concrete type equality and matching formal positions separately.

[Class#update](../../ENTRY_CONSTRUCTION.md#omitted-keywords-and-explicit-nil)
distinguishes omission from an explicit nil. Forwarding the old location
by mistake still passes the type check and declaration equality. JSON
reveals the stale location. Lean proves when two symbolic calls cover
every subset of keywords. CRuby checks all 128 subsets independently.

[RBS::Sorter](../../ENTRY_CONSTRUCTION.md#two-updates-in-rbssorter) calls
`update` twice on three declaration kinds. A stale array in the first
call can disappear from the final result. Lean distinguishes forwarding
at each call from forwarding at the last one. The test traces all 24
calls in the original and three mutations.

[A nested class](../../ENTRY_CONSTRUCTION.md#when-the-next-array-depends-on-the-first-result)
exposes a lost recursive result. The second call forwards its local, but
that local now contains the old child. With methods already in order the
written RBS is byte-identical. Reversing the input order reveals the
difference. Lean separates this particular observation from agreement
for every pure continuation.

[Removing the intermediate declaration](../../ENTRY_CONSTRUCTION.md#removing-an-intermediate-declaration)
preserves final fields in the pure model. The local edit produced equal
RBS and JSON on 90 bundled signatures, with 476 declaration constructions
instead of 952. A subclass initializer exposed changes in publication,
identity and exceptions. The remaining two files hit [a class alias
failure in the unmodified RBS 4.2.0 gem](../../ENTRY_CONSTRUCTION.md#a-failure-in-the-unmodified-gem).

[A one-line experiment](../../SORTER_BUCKETS.md) adds the missing array to
the original sorter in isolation. All 92 files now sort and reparse.
The previous 90 successes retain identical RBS and JSON. Lean proves
the bucket properties for an already classified sequence. Applying
the proof assumes the sequence matches Ruby's actual branch choices
and appended values.

[Steep and Scarp](../../SORTER_BUCKETS.md#what-steep-and-scarp-report) both
report the missing field as a hint on the sorter's inline assertion.
The default threshold hides it. Passing the same hash directly as a
method argument produces an error at the default threshold. The
comparison checks the exact diagnostic spans for both tools.

A separate [Steep 2.1.0 language server replay](../../GENERIC_READERS.md) uses an emoji before the diagnostic span. The server sends Unicode scalar columns even though the LSP default is UTF-16 in this session. Interpreting the columns as UTF-16 moves both ends of the highlight one position to the left. An ASCII control agrees in both units.

[Alias routing](../../SORTER_BUCKETS.md#which-alias-reaches-which-branch)
connects the class patterns in Ruby with the RBS class hierarchy.
Class and module aliases reach the missing array. Method aliases take
a different branch. Two scopes reuse the same names with opposite
instance and singleton return types. The replay checks all four signatures.

[Sorting attributes](../../SORTER_VISIBILITY.md) in RBS 4.2.0 changed 28
of 80 access decisions in the fixtures. The method types stayed the
same. The experiment follows the temporary visibility, the emitted
markers and the alias target, then checks actual calls in Ruby.

[Two candidate edits](../../SORTER_VISIBILITY.md#comparing-two-local-edits)
show why keeping every temporary visibility is insufficient. Eight
previously public methods become private. Correcting singleton defaults
as well preserves the 80 tested access decisions. The
[Lean replay](../../test/VisibilityEdit.lean) checks which policy works for
all input and output marker sequences within the three-edit model.

[Omitting redundant modifiers](../../SORTER_VISIBILITY.md#emitting-only-necessary-modifiers)
reduces the affected files from 67 to one among 90 successful sorts.
The proof checks when omission preserves access at a given output
position. The corpus comparison separately records missing imports
and the difference between declared and runtime access.

[Sorting signatures with `use`](../../SORTER_USES.md) changed the resolved
`Comment` type from `::Prism::Comment` to `::RBS::AST::Comment` and left
two names unresolved in RBS 4.2.0. Forwarding the directives preserved
all three method types. Lean characterizes when dropping an explicit
binding preserves a reference under fixed fallback lookup.

[An unchanged wildcard import](../../SORTER_USES.md#when-the-directives-stay-unchanged)
can silently redirect `Gone?` from `::Lib::Gone?` to `::Gone?` when a
class is deleted. A later explicit alias can override the wildcard.
Across ten edits on each of RBS 4.2.0 and 4.3.0, three kept the same
existing target. Lean checks ordered lookup and target existence in
both environments.

[Running `rbs validate`](../../SORTER_USES.md#what-validation-detects)
on 16 edits per version accepted 9 on 4.2.0 and 11 on 4.3.0. In each
version only 3 kept both the selected declaration and valid explicit
imports. The experiment checks the original clauses too, including a
binding hidden by a later alias.

[A client reading `input.value&.size`](../../SORTER_USES.md#following-the-result-into-a-client)
expects `Integer?`. When the receiver switched classes, Steep and Scarp
reported a new error only for the change to `String?`. All 18 checks
matched Lean, including a wider consumer and a control that rejects nil.
With an unchanged `Integer?` type, CRuby returned either 7 or 11.

[Type parameter references](../../TYPE_BOUNDS.md) can survive class deletion.
For `[X < Lib::Gone] () -> X?`, ordinary traversal saw only `X?`.
Validation and both checkers passed even with the missing bound and
a call to the method. Lean characterizes which references a scan must
include to establish existence for any declaration inventory.

[Nested bounds](../../TYPE_BOUNDS.md#nested-occurrences-in-a-bound) contained
14 occurrences of the deleted name. Checking only root names found one.
Recursive traversal found all 14 on both RBS versions. Comparing name
spans also caught a duplicated Proc argument that masked a missing self
reference while preserving the counts of each name.

[Renaming type parameters](../../TYPE_BOUNDS.md#renaming-a-variable-at-the-root)
left the root variable in `B < A` unchanged in both RBS versions.
Reopening a class then failed, and a generated `.new` could capture
the class's `A` in a method bound. Applying substitution to the whole
root in a separate worker preserved the selected parameter in 15 cases.

[Explicit type arguments](../../TYPE_BOUNDS.md#explicit-type-arguments-at-a-constructor-call)
exposed a second issue. Steep compared String with the variable `P`
even when `P` had been supplied as String. After that comparison failed
it used `untyped` for the last parameter. A Float argument then passed
both checkers at the default threshold. Using a fixed String bound
caught it.

[Four isolated Steep runs](../../TYPE_BOUNDS.md#two-independent-stages)
separated renaming the bound variable from applying the earlier type
arguments. Applying the arguments alone caught all four Float errors
but still disagreed with the source signature on four of 32 calls.
With both changes, all 32 decisions matched. Lean proves why the
shadowing example needs both operations in the model.

[Recovery after an earlier type error](../../TYPE_BOUNDS.md#recovery-after-a-failed-first-bound)
let six dependent comparisons proceed against `untyped` in the experimental
Steep worker. Three would have failed with the original type argument.
Lean shows why retaining the first result matters and when a fixed
second bound gives independent evidence. Both installed checkers accepted
the method implementation. Four calls without default diagnostics failed
in CRuby before the method returned.

[Three providers with the same signatures](../../TYPE_BOUNDS.md#where-the-call-fails)
gave different failure sites. Moving an operation onto the second argument
inside the provider left all eight final values or exception receivers
unchanged. Four exceptions occurred before the caller received a value.
Lean distinguishes delivery, the failure site and the final result.

[Array.try_convert in RBS core](../../TYPE_BOUNDS.md#a-forward-reference-in-arraytry_convert)
refers to U before declaring it in `[A < Array[U], U]`. Ordinary calls
exercised all three overloads. With explicit type arguments, the Steep
worker applying the full list recovered four concrete array results.
Lean checks the first bound for arbitrary finite arrays and constructs
a witness for failure.

[An append through the returned array](../../ARRAYS.md#appending-through-the-result-of-arraytry_convert)
can break the original element contract. In the Steep worker a wider
concrete result type allowed an empty string to enter an integer array.
A copy protected the original. Lean proves the condition for all
permitted appends and checks both arrays in 12 executions.

[Grouping a type argument](../../TYPE_BOUNDS.md#reading-an-explicit-type-argument-list)
in `Hash.try_convert` hid the second type from Steep in four examples.
Both installed CLIs missed the resulting invalid `bit_length` call.
Lean proves when scanning from the reported end of each type preserves
the full list of arguments.

[A separate Steep worker](../../TYPE_BOUNDS.md#rechecking-argument-spans-in-the-original-buffer)
read each complete type list and reparsed the spans in the original
file. It caught all 14 invalid calls, including six missed by the
installed parser. Lean checked 52 ranges, including an emoji followed
by a comma inside a literal.

[Ownership of explicit type arguments](../../TYPE_BOUNDS.md#which-call-owns-an-explicit-type-argument-comment)
compares the receiving selector coordinates for 44 installed comments.
One reformat of RBS::Buffer#lines detached the annotation and another
retargeted it to an enclosing call. Lean compares the owner lists.
Four further controls expose traversal rules outside the ordinary
selector projection.

[Factory call arguments and explicit annotations](../../TYPE_BOUNDS.md#factory-call-arguments-and-explicit-annotations)
compares the interiors and endpoints of `Data.define` and `Struct.new`.
The same comment was ignored or produced argument mismatches in both
checkers after reformatting fields taken from installed declarations.
The attached Ruby block uses a different interval.

[Explicit annotations around Ruby declarations](../../TYPE_BOUNDS.md#explicit-annotations-around-ruby-declarations)
compares excluded class headers with one masked line in a method
header. A reformat of the default Set constructor in
`RBS::Types::Variable#free_variables` changed the instantiated type
while both checkers remained quiet and CRuby preserved the result.

[Explicit annotations around interpolated strings](../../TYPE_BOUNDS.md#explicit-annotations-inside-interpolated-strings)
compares the enclosing source ranges of six controls. Converting the
RBS command-line banner from a heredoc to a quoted string made
the same comment attach to join. CRuby kept the same output and
both checkers emitted a hint only in the quoted variant.

[Calls paired with their type arguments](../../TYPE_BOUNDS.md#comparing-calls-with-their-resolved-type-arguments)
compares the ordered, alias-expanded arguments of each identified
call. Comparing call IDs and argument vectors separately missed
a swap. Identical qualified alias names could expand to different
types. Lean replayed the pairs and reported a changed call or an
ambiguous ID.

[Selector transport for an actual edit](../../TYPE_BOUNDS.md#transporting-a-call-selector-through-a-replacement)
follows the original `map` in `RBS::Buffer#lines` using unchanged
byte ranges. It distinguishes the retained and detached argument
and rejects a same-spelling selector introduced by the edit.

[Factory annotation precedence](../../TYPE_BOUNDS.md#outer-annotations-can-change-the-factory-mask)
compares opening applications and closing assertions with and
without a block. Steep attached some applications to the outer
call without reading their arguments in method checking.

[Array#map specialization](../../TYPE_BOUNDS.md#an-unchanged-explicit-argument-can-specialize-a-different-block)
compares the same explicit argument and result type under two
receiver signatures. The instantiated block parameter changes,
and RBS::Test rejects the altered dependency signature on the
observed original buffers.

[CRLF position lifting](../../TYPE_BOUNDS.md#lifting-type-argument-comment-positions-across-crlf)
shows when an unchanged type argument disappears after newline
normalization. The replay checks the raw and normalized ranges
and recovers the attachment from the lifted comment.

[CRLF checker replay](../../TYPE_BOUNDS.md#lifting-a-crlf-annotation-through-method-checking)
matches LF attachment, explicit arguments and diagnostic
locations with a lifted CRLF source view.

[Multiple CRLF comments](../../TYPE_BOUNDS.md#lifting-multiple-annotations-without-conflating-shared-reads)
checks shared type argument comments and a value assertion in
the same source. The replay detects a missing argument vector
even when the diagnostics stay the same.

[Assertion-preserving extraction](../../TYPE_BOUNDS.md#the-value-type-after-extracting-an-asserted-argument)
compares two Tydy outputs with identical consumers. A later
append distinguishes their local types even though Ruby
produces the same array.

[Expected types in extract-local](../../TYPE_BOUNDS.md#expected-types-and-empty-arrays-in-extract-local)
tracks a contextual element type through an edit. The same
consumer can coexist with an untyped producer, and the empty
runtime array conforms to both tested domains.

[Explicit Array arguments](../../TYPE_BOUNDS.md#explicit-array-arguments-in-a-nested-identity-call)
trace a type argument into an identity call's parameter,
result and nested empty array.

[Nested generic context](../../TYPE_BOUNDS.md#a-nested-generic-call-can-interrupt-contextual-typing)
shows an outer explicit argument preserve the selected contract
while the inner element remains untyped.

[String indexing overloads](../../TYPE_BOUNDS.md#equal-result-types-can-hide-different-string-indexing-overloads)
compares selected declarations with the same result type.
A mixed argument can lose the nested selection while keeping
the enclosing map's explicit argument and result.

[Bracket identity through extraction](../../TYPE_BOUNDS.md#string-indexing-overloads-across-a-real-extraction)
transports the two bracket tokens through a real Tydy edit
and checks the chosen declaration and the observed String value.
Changing the extracted argument from `0...2` to `0` keeps the
`String?` result type but selects a different declaration and
returns `"t"` instead of `"te"`.

[Receiver and index evaluation order](../../TYPE_BOUNDS.md#receiver-evaluation-can-affect-an-extracted-index)
records the actual Tydy refusal and models the different runtime
events under a forced extraction despite a shared overload.


[Direct constant declaration locations](../../TYPE_BOUNDS.md#direct-constant-declaration-locations)
distinguishes a selected owner from other definitions of the
same name and checks preservation of the transported declaration.

---

[Japanese](README.ja.md)
