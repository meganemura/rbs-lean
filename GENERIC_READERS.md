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

The [construction check](ENTRY_CONSTRUCTION.md) follows the actual
initializer assignments and separately checks input types, object
identity and result types.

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

## Rechecking files and proof scope

[The verifier](script/verify_reader_swap.rb) accepts the exact RBS
4.2.0 `environment.rbs` above or its equal-argument control as input.
The other file must match a reversal of the two formals and one of the
64 combinations of leaving or exchanging the actual arguments at the
six child sites. All other bytes must stay fixed. This deliberately
bounded check rejects a changed comment, a different superclass or
an unrelated edit.

Generate the examples in a fresh directory. The command writes
signatures and a JSON order record for each generated edit.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
out=$(mktemp -d)
d="$out/files"
bundle exec ruby script/reader_swap.rb "$d" > "$out/report.json"
v=script/verify_reader_swap.rb
before="$d/original.rbs"
after="$d/original_coordinated.rbs"
orders="$d/original_coordinated.json"
```

### Compare the two signatures

```sh
bundle exec ruby "$v" check "$before" "$after"
bundle exec ruby "$v" check "$d/equal_control.rbs" "$d/equal_control_coordinated.rbs"
```

With two files, `scope` is `concrete`. The verifier reports every changed
reader and the possible argument orders for each subclass. In the
second command, `changed` is empty and `ambiguous` contains
`::RBS::Environment::GlobalEntry`. The orders `[0,1]` and `[1,0]` both
match. There is no claim about which operation happened.

The byte comparison is independent of the type check. The verifier
rebuilds each projected signature using RBS::DefinitionBuilder and
compares it with Lean. For these accepted inputs, the orders permitted
by the bytes must agree with the orders computed from the resolved
types. [ReaderSwap.ambiguous_iff](Rbs/ReaderSwap.lean) proves exactly
when both orders are possible for a given type pair.

### Issue and verify a concrete proof

```sh
bundle exec ruby "$v" issue "$before" "$after" > "$out/concrete.lean"
bundle exec ruby "$v" verify "$before" "$after" "$out/concrete.lean"
```

Each child has a theorem about compatible orders and another about the
preservation of both concrete reader results. The equal-argument control
also admits a concrete proof despite its ambiguity.

### Include a specified operation

```sh
bundle exec ruby "$v" issue "$before" "$after" "$orders" > "$out/operation.lean"
bundle exec ruby "$v" verify "$before" "$after" "$out/operation.lean" "$orders"
lake env lean -DwarningAsError=true test/SingleEntryProof.lean
```

With a complete order record, `scope` is `operation`. The
[checked-in example](test/SingleEntryProof.lean) includes six additional
pairs of theorems. Each pair verifies that the specified operation
produces the edited arguments and preserves both readers for **every**
argument pair. The verifier checks consistency of the record. The
meaning of an externally supplied record remains conditional on its
accuracy. A matching hash cannot authenticate a historical operation.

These two checks intentionally exit 1 for different reasons.

```sh
bundle exec ruby "$v" check "$before" "$d/original_missed_GlobalEntry.rbs"
bundle exec ruby "$v" check "$d/equal_control.rbs" "$d/equal_control_missed_GlobalEntry.rbs" "$d/equal_control_missed_GlobalEntry.json"
```

The first reports `changed` with two affected readers. The second reports
`not_universal` with no concrete type change. Malformed or contradictory
input exits 2. A proof that differs from regeneration exits 1. Successful
checks exit 0.

### Trust boundary

The file adapter checks hashes and inventory, identifies source spans,
resolves names and generates Lean declarations. The verifier runs the
[Lean source check](#checking-source-edits-one-site-at-a-time) before
loading the edited signatures. Running a generated proof directly checks
the reader theorems only. To bind them to the original and edited files, use
`verify`. It regenerates the proof with file digests, compares every byte
and runs Lean only on the regenerated source. Changing the record bytes
requires reissuing an operation proof. The two proof scopes are distinct.

## Checking source edits one site at a time

The verifier used to generate all 64 whole files for each comparison.
It now asks Lean which operations are possible at each site. A site
contains four text fragments in order.

| Part | Example |
| --- | --- |
| Text after the preceding site up to the first slot | `class GlobalEntry < SingleEntry[` |
| Left slot | `Symbol` |
| Separator | `, ` |
| Right slot | `AST::Declarations::Global` |

The leading fragment also contains every intervening byte, including
comments and newlines. One final fragment holds the rest of the file.
The two slots can have different lengths. Exchanging them moves the
separator but leaves the total width of that site unchanged. This is
why the verifier can consume one site at a time without assuming that
the original slot offsets still apply to the output.

The [source model](Rbs/SwapSites.lean) reconstructs the original from
the supplied fragments. At the first site it requires the two formals
to exchange places. At each subsequent site the arguments may stay
in place or change places. All remaining text must match exactly.

* `width` proves that swapping two slots preserves their combined span.
* `scan_iff` proves that the complete operation lists represented by
  the individual choices are exactly the histories that generate the
  supplied output under whole-file enumeration. It covers arbitrary
  numbers of sites, including ambiguous choices.
* `check_iff` requires both exact original reconstruction and an allowed
  edit producing the complete output. `choices_iff` characterizes every
  compatible operation list returned by a successful check.

For example, this JSON Lines request to `--swap-sites` returns
`choices: [[true],[false,true]]`. The first site swaps. Both orders
at the second site produce the same text.

```json
{"id":"example","before":"Base[X, YY] Child[T, T]","after":"Base[YY, X] Child[T, T]","sites":[["Base[","X",", ","YY"],["] Child[","T",", ","T"]],"tail":"]"}
```

The [independent file test](test/method/swap_sites.rb) retains the
whole-file Ruby enumerator. The 64 histories for the unmodified input
produce 64 distinct outputs. The 64 for the equal-argument control
produce 32. The test recovers the exact histories of all 96 files
from the returned choices. Further tests reject changed separators,
comments, labels, line endings, missing sites and stale originals.

The file interface requires valid UTF-8 and applies no normalization.
Lean compares lists of Unicode characters, so reconstruction and exact
comparison also preserve the UTF-8 bytes on this input domain. The
original RBS parser still determines which spans denote type arguments
and which child owns them. The source theorem assumes this segmentation
and does not verify the parser. The verifier separately checks that
the possible orders agree with those derived from the resolved types.

`SwapSites.byte_split` proves that the original site's UTF-8 byte length
still splits the replacement from the untouched suffix after a swap,
even if the two slots use different numbers of bytes. The Ruby
regression prepends ASCII, accented, Japanese and non-BMP characters
to the installed RBS signature. The character range selects `Symbol`;
using its character offsets as byte offsets selects `Entry[` instead.
The actual slot exchange preserves the bytes outside both spans.

### Source columns

The [column model](Rbs/SourcePosition.lean) distinguishes UTF-8 bytes,
Unicode scalar values and UTF-16 code units within one decoded line.
The executable decoder returns a scalar index only when the supplied
column is an exact boundary. `decode_iff` proves the accepted indices
are precisely the in-range prefixes with that column. UTF-16 columns
exceed scalar columns by the number of supplementary characters in the
prefix, as proved by `utf16_extra`.

The [RBS observation](test/method/source_position.rb) takes real name
locations from signatures with ASCII, accented, Japanese and non-BMP
prefixes. It compares the start and end positions with all three units
and checks rejection inside a UTF-8 sequence or between UTF-16
surrogates. The model assumes that the correct decoded line and column
unit were supplied. It does not decide which unit a diagnostic protocol
uses or check that RBS selected the right source span.

The [language server observation](test/method/steep_source_position.rb)
starts Steep 2.1.0 over standard input and output. For
`%a{🍀} type emoji = Missing`, Steep publishes columns 19 to 26.
Both endpoints are Unicode scalar counts. The UTF-16 columns for
`Missing` are 20 to 27. The initialization response omits
`positionEncoding` with either UTF-16 alone or UTF-8 and UTF-16
offered. LSP uses UTF-16 by default in this case. Interpreting the
published columns in that unit shifts both endpoints by one scalar.
An ASCII control agrees in both units. Lean checks the interpretation
of all observed endpoints. The adapter still relies on the encoding
that each checker and interface actually use.
