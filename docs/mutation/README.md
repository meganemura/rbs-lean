# Mutation and evaluation order

[Project overview](../../README.md)

## Check reads and writes on a shared tuple

Passing `[Integer]` to `[Integer | String]` permits all existing reads.
A method can then write `""` at index 0. The caller still expects an
integer. Use the observation bundle to compare the two contracts.

```sh
bundle exec ruby script/tuples.rb read '[Integer]' '[Integer | String]'
bundle exec ruby script/tuples.rb shared '[Integer]' '[Integer | String]'
```

The second query returns a write witness, including the original array,
index and new value. [The proof](../../Rbs/Tuple.lean) covers fixed lengths and
in-bounds assignments. See [the tuple experiment](../../TUPLES.md) for the
supported syntax, JSON protocol and a reproducible Ruby failure accepted
by both static checkers.

## Can an array assignment introduce nil?

Even when both sides use `Array[Integer]`, assigning past the end of an array can fill the gap with `nil`. Run this example with the observation bundle.

```sh
bundle exec ruby script/generic_array.rb assign 'Array[Integer]' 'Array[Integer]' 1
```

The command exits with status 1 and gives a counterexample. Starting with `xs = []`, `xs[1] = 1` produces `[nil, 1]`. A guard requiring at least one element prevents this gap only if the array still has at least one element at the write. Calling `xs.clear` in between invalidates that guarantee.

See the [array experiments](../../ARRAYS.md) for reads, appends, indexed writes and the limits of the length proof.

## Preserve evaluation in indexed assignments and safe navigation

For `receiver()[index()] ||= rhs()`, an expansion can cache the receiver and index to preserve their evaluation order and avoid calling them twice. The Lean model checks results and state, including modeled exceptions. The new locals must be fresh and unobservable to the operations being compared.

Moving an argument outside `receiver&.method(argument())` can run it even when the receiver is nil. With receiver evaluation kept first, the model permits this move only when the skipped argument would return normally and leave observable state unchanged. The [array experiments](../../ARRAYS.md) describe the assumptions and replays on RBS and Steep source.

---

[Japanese](README.ja.md)
