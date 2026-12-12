# Homogeneous arrays

Can a method taking Array[B] use a caller's Array[A] and preserve
the caller's element type? Compare reading, appending, and writing at
a fixed nonnegative index. From the observation bundle run

```sh
bundle exec ruby script/generic_array.rb read 'Array[Integer]' 'Array[Integer | String]'
bundle exec ruby script/generic_array.rb append 'Array[Integer]' 'Array[Integer | String]'
bundle exec ruby script/generic_array.rb assign 'Array[Integer]' 'Array[Integer]' 1
```

The first succeeds. The second can append a string. The third can
insert nil even though both element types are Integer. Starting from
an empty array, `xs[1] = 1` produces `[nil, 1]`. The
[regression case](test/array/gap.rb) raises NoMethodError on
`xs.fetch(0).bit_length`. Both pinned static checkers accepted it.
RBS::Test detected the mutated argument with that exception as cause.

[GenericArray.witness_none_iff](Rbs/GenericArray.lean) proves the
decision equivalent to accepting every source snapshot and preserving
its contract for every modeled write the target permits. A failed
read has a singleton witness. Every unsafe write is exposed on an
empty array. For assignments, [store_iff](Rbs/GenericArray.lean)
isolates the nil obligation precisely when the index exceeds the length.
The model assumes ordinary successful Array writes, arbitrary finite
lengths and unbounded natural indices. It excludes overridden methods,
frozen receivers, allocation failures and negative offsets.

The JSONL mode `--array` takes an id, source and target element domains
as in the tuple checker, and an access string. Only assign takes an
index. Exit codes for the Ruby command are 0 for preservation, 1 for
a witness and 2 for unsupported syntax.

RBS 4.2.0 declares Array with unchecked covariant elements. The read
prediction matched Steep and Scarp on 64 pairs, 25 of which passed.
Of those 25, 17 admitted a harmful append. At index 1 the same 17
admitted a harmful value and five more admitted harmful padding.
These are differences between checking a call and guaranteeing the
postcondition of an alias. The experiment does not attribute them to
an implementation bug. The eight types are a selected corpus, not an
estimate of production risk.

## A length guard before the write

`Scores#update_if_nonempty` returns early when `xs.length < 1`.
At `xs[1] = 1`, the remaining arrays therefore have length at least one
if nothing changes the array between the guard and the store. Both
the append and overwrite cases preserve `Array[Integer]`.

`GenericArray.guardedStoreSafe_iff` connects the executable predicate to
preservation for every initial array at or above the given minimum and
every admissible written value. If the minimum is below the index, an
array of exactly the minimum length makes the nil obligation necessary.
Either way, the written value must still fit the source element type.
The Lean predicate takes the minimum as input. Extracting and checking
that fact from arbitrary Ruby control flow remains open.
`Scores#clear_and_update` adds `xs.clear` between the guard and the store.
Its nonempty input `[2]` becomes `[nil, 1]`, and the next read raises
`NoMethodError`. Steep and Scarp accept both methods. The next
experiment is to extract the guard and reject reuse of its length fact
across a call that can mutate the array, including through an alias.
