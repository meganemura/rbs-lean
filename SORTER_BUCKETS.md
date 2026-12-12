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
