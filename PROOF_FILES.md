# Rechecking an edit with Lean

[Payable.lean](test/Payable.lean) is an example generated from a real
`extract-local` edit of the shop fixture. The original computes
`yen + (tax || 0)`. The edit binds `surcharge = tax || 0` first, then
adds that local to `yen`. The final theorem, `PriceCertificate.preserves`,
states that each admitted call yields the same modeled integer result.
It uses the substitution theorem for the local and the
[arithmetic comparison](ARITHMETIC.md).

## Check the theorem

From a trusted checkout with the pinned Lean toolchain, run

```sh
lake build
lake env lean -DwarningAsError=true test/Payable.lean
```

This checks the Lean definitions and proof. It does not read Ruby or
RBS. Treat arbitrary Lean files like source code. For a received proof
file use the verification command below.

## Bind a proof to the input files

After installing the observation bundle, supply the same method selector
and four input paths in both commands. The order is the original Ruby
and RBS followed by the edited Ruby and RBS. Repeat the RBS path when
the signature file is unchanged.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/arithmetic_certificate.rb issue 'Invoice#payable' \
  old.rb old.rbs new.rb new.rbs > Payable.lean
bundle exec ruby script/arithmetic_certificate.rb verify 'Invoice#payable' \
  old.rb old.rbs new.rb new.rbs Payable.lean
```

The first command emits a Lean file after checking it. A different
result gives a JSON counterexample on standard error and exit 1.
The second command reparses the four inputs, reconstructs the file,
checks byte equality, and runs Lean on the regenerated proof only.
It does not call the JSONL decision executable. A stale file returns
`mismatch` and exit 1. Unsupported input or a failed proof check gives
exit 2. Successful verification prints `verified` and the proof digest.
A changed comment elsewhere in an input file requires regeneration.

The hashes in the comments bind the inputs through the replay tool.
They are not part of the Lean theorem and do not authenticate the
author. File verification depends on trusted versions of the extractor,
renderer, Lean libraries and toolchain. It assumes the dispatch and
integer semantics in the arithmetic model. It makes no claim about the
behavior of unrelated methods, reflection or changes to the Ruby VM.

The [integration test](test/method/arithmetic_edit.rb) compares the
example byte for byte with the output from the pinned Tydy checkout.
It also checks the reverse inline and a type-correct edit that changes
the fallback from zero to one.

## What can still change?

A debugger can observe local variables. The integration test uses a
CRuby return event for `Invoice#payable(200, tax: 20)`. Both executions
return 220. The original binding exposes `yen` and `tax`. The extracted
one also exposes `surcharge`. This is outside the result equality
proved by `PriceCertificate.preserves`. A client relying on that local
environment needs a different guarantee.
