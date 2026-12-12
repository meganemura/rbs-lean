# A missing array in RBS 4.2.0's sorter

Sorting [this signature](test/method/sorter_alias.rbs) with the original
gem raises `NoMethodError` at `lib/rbs/sorter.rb:131`.

```rbs
module M
  class C = Object
end
```

The class alias reaches `partitioned[:other_decls] << member`. The
`partitioned` record in `sig/sorter.rbs` requires `other_decls: Array[member]`.
The Ruby hash initializes 18 other arrays. Its final
`members.push(*partitioned[:other_decls])` tolerates a missing key because
splatting nil contributes no elements. Appending to nil fails earlier.

## Reproduce the comparison

Use the [original failure command](ENTRY_CONSTRUCTION.md#a-failure-in-the-unmodified-gem)
to see the exception. After building the project and installing the pinned
observation bundle, run the independent comparison.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/sorter_buckets.rb --proof | cmp - test/SorterLayout.lean
lake env lean test/SorterLayout.lean
bundle exec ruby test/method/sorter_buckets.rb
```

The [adapter](script/sorter_buckets.rb) starts from the installed original
source. Its only candidate adds one line.

```diff
 partitioned = {
+  other_decls: [],
   type_alias_decls: [],
```

The test runs the alternate method in an isolated subclass. Both versions
keep the two original updates. The installed gem remains unchanged.

## Three separate checks

1. **The record.** RBS::Test checks the real initialization hash against
   the resolved record on the minimal example. The original fails and the
   edited version passes. The fallback item fits the declared array element
   type and the completed record passes.
2. **The append sites.** Prism identifies 21 appends to 19 distinct
   destinations. Only `other_decls` is missing initially. TracePoint
   confirms the class alias reaches that exact branch with the missing
   key. The edited hash gives it an independent empty array.
3. **The result.** The fallback array appears once at the end of the
   output order. The test checks object identity and order for multiple
   aliases. It writes each result with RBS::Writer and parses it again,
   checking alias scopes, names and targets.

The [regression](test/method/sorter_buckets.rb) runs on all 92 bundled
signature files. The 90 that previously succeeded produced byte-identical
RBS and JSON. Both `sig/ast/ruby/annotations.rbs` and
`sig/ast/ruby/members.rbs` now sort and reparse in the isolated version.

## What Lean verifies

[SorterBuckets](Rbs/SorterBuckets.lean) starts with an **already classified**
sequence of destination keys and values. Applying the proof to Ruby
assumes this sequence agrees with the real branch choices and payloads.
The proof does not establish that classification. A syntactic append
site alone also provides no witness that an actual input reaches it.

* `run_iff` characterizes successful execution and the ordered contents
  of every array after all appends.
* `safe_iff` proves success for every sequence over the allowed destinations
  exactly when each destination is initialized. A single event targeting
  a missing array witnesses failure.
* `extend` proves that adding one initially empty array preserves the
  contents after an already successful sequence.
* `delivered` proves ordered delivery for one unchanged array in a
  duplicate-free output order containing its key. Other arrays may have
  been sorted.

The [generated file](test/SorterLayout.lean) instantiates these claims
with the exact key lists and records the Ruby and RBS source hashes.
The Ruby parser, extractor and replay remain trusted. The fallback claim
assumes its contents are unchanged before emission. The model omits
visibility markers, side effects, dynamic overrides and writer semantics.
The byte comparison is evidence on the measured files.

## What Steep and Scarp report

Steep 2.1.0 and Scarp 0.1.0 both detect the missing field in the
original `sorter.rb`. Each reports a **hint** at the inline assertion
`#: partitioned`. The default threshold hides it. At
`--severity-level=hint` each shows `Ruby::FalseAssertion` from 34:22
to 53:24. The one-array edit removes that diagnostic.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/sorter_diagnostics.rb --probe
bundle exec ruby script/sorter_diagnostics.rb --check
```

The [comparison](script/sorter_diagnostics.rb) creates a temporary
Steepfile with the installed `rbs` and `prism` libraries. Each run checks
a byte-for-byte copy of the original sorter or the isolated one-array
edit. A separate `probe.rb` uses the same hash literal and the gem's
`RBS::Sorter::partitioned` type in four contexts. The Steepfile is local
to the experiment. It does not run the upstream project's CI.

| Checked source | Default threshold | Additional finding with hints |
| --- | --- | --- |
| Original sorter with inline assertion | none | Ruby::FalseAssertion |
| Probe with inline assertion | none | Ruby::FalseAssertion |
| Probe with `@type var` declaration | none | Ruby::IncompatibleAssignment |
| Probe passing the hash to a typed method | Ruby::ArgumentTypeMismatch | none |
| Probe returning the hash from a typed method | Ruby::MethodBodyTypeMismatch | none |
| Control passing 123 to the same typed method | Ruby::ArgumentTypeMismatch | none |

Both tools produced the same table. Neither reported a separate error
when the probe passed the already asserted or annotated local to that
method. The direct argument check points to the hash itself. The return
check points to the method name. With the corrected hash only the integer
control remains. Each of the eight invocations must yield exactly one
control error. The test reads saved expectations instead of interpreting
the command's exit status as a count of diagnostics.

### Positions

The [22 recorded diagnostics](test/method/sorter_diagnostics.tsv) include
the tool, threshold, variant, file, site, severity and code. The saved
ranges use one-based lines and zero-based Unicode character columns in
these examples. The script derives zero-based UTF-8 byte columns, UTF-16
code-unit columns and absolute character and byte offsets. End positions
are exclusive. Both the character and byte slices must match the expected
source text.

For example, a clover emoji before the direct call puts the original
probe's hash at line 46, character column 16. The corresponding UTF-8
byte column is 19 and the UTF-16 column is 17. These observations concern
the saved expectation files. They do not specify an LSP client's position
encoding.

This comparison measures the two pinned tools. The Lean result above
still assumes the classified event sequence agrees with Ruby. Showing
a diagnostic on the initial hash provides no proof of runtime dispatch.
