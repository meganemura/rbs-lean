# rbs-lean

A Lean 4 checker for Ruby RBS types. It proves when one record type can replace another and gives counterexamples when substitution fails. The read-only record check compares types with the same keys and distinguishes a missing key from a present `nil`.

Development status: the models of Ruby expression semantics and of conditional derivation (a type that holds under named hypotheses, withdrawn when one is refuted) are developed for now inside [sigfactory](https://github.com/meganemura/sigfactory), under `verification/lean/`, together with the tool that uses them. The parts that know no library or application are planned to move into this repository later, so that other tools can use them.

## Build and run

Run this from the repository root with Lean 4.36.0 and Lake. The checker has no external dependencies.

```sh
lake build
echo '{"id":"example","source":{"required":false,"nullable":true},"target":{"required":true,"nullable":false}}' | .lake/build/bin/rbs-check
```

The source allows an empty record, which the target rejects. The response includes that record as the witness.

```json
{"id":"example","ok":false,"failed":["missing_key","nil_value"],"witness":{}}
```

## Compare a refactoring's explicit type arguments

Use `rbs-check --type-argument-pairs` when an extractor has matched the
same Ruby calls before and after an edit.

```sh
echo '{"id":"roundtrip","beforeCalls":["use","pick"],"afterCalls":["use","pick"],"links":[["use","use"],["pick","pick"]],"before":[["use",["Symbol"]],["pick",["String"]]],"after":[["pick",["String"]],["use",["Symbol"]]]}' | .lake/build/bin/rbs-check --type-argument-pairs
```

Each program names the calls it makes. `links` pairs one program's call
with the other's. Each side reports every one of its calls once. Supply
`null` when that program's call has no explicit type arguments. A missing
row is an input error. Leaving a call out of `links` while that program
still makes it fails `coverage`. A pairing that is not those calls fails
`correspondence`. A changed list fails `type_arguments` and names both
sites. Argument order within a call matters. An omission belongs to the
program that was measured. It is not evidence for a different program.

## Run the checks

With Lean and Ruby installed, run `./script/check_core.sh` from the repository root to audit the proofs and test the CLI. See the [checker comparisons](docs/checker-comparison/README.md#repeat-the-checker-observations) to reproduce the external checker results.

## Documentation

- [Research goals](docs/goals.md) and [Lean verification skill](.agents/skills/rbs-lean-verification/SKILL.md)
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
