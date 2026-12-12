# rbs-lean

A Lean 4 checker for Ruby RBS types. It proves when one record type can replace another and gives counterexamples when substitution fails. The read-only record check compares types with the same keys and distinguishes a missing key from a present `nil`.

## Build and run

Run this from the repository root with Lean 4.24.0 and Lake. The checker has no external dependencies.

```sh
lake build
echo '{"id":"example","source":{"required":false,"nullable":true},"target":{"required":true,"nullable":false}}' | .lake/build/bin/rbs-check
```

The source allows an empty record, which the target rejects. The response includes that record as the witness.

```json
{"id":"example","ok":false,"failed":["missing_key","nil_value"],"witness":{}}
```

## Run the checks

With Lean and Ruby installed, run `./script/check_core.sh` from the repository root to audit the proofs and test the CLI. See the [checker comparisons](docs/checker-comparison/README.md#repeat-the-checker-observations) to reproduce the external checker results.

## Documentation

- [Record and scalar checker](docs/records/README.md)
- [Compare Steep, Scarp and RBS::Test](docs/checker-comparison/README.md)
- [Reader contracts and enum values](docs/reader-contracts/README.md)
- [Call binding and method contracts](docs/method-contracts/README.md)
- [Ruby and RBS source experiments](docs/source-experiments/README.md)
- [Mutation and evaluation order](docs/mutation/README.md)

The [plan](PLAN.md) and [experiment log](EXPERIMENTS.md) record the assumptions and results of each investigation.

## License

[MIT](LICENSE)

---

[Japanese](README.ja.md)
