---
name: rbs-lean-verification
description: Develop or reproduce Lean 4 models of RBS in rbs-lean. Use for subtyping, executable oracles, checker disagreements, Ruby witnesses, and shared evidence for refactoring validation.
---

# Verify an RBS property with Lean

Work from the rbs-lean root. Read [the research goals](../../../docs/goals.md), [the current decision](../../../PLAN.md) and the corresponding entry in [the experiment log](../../../EXPERIMENTS.md). Check the working tree and keep any existing changes.

## Reproduce an existing result

Use the version in [lean-toolchain](../../../lean-toolchain). From the repository root, the core gate needs Lean and Ruby.

```sh
sh script/check_core.sh
```

For a focused experiment, reproduce index extraction with an effectful receiver. The observation bundle in CI uses Ruby 3.4.8 on x86-64 Linux.

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" BUNDLE_FROZEN=true
ruby -S bundle check || ruby -S bundle install
lake build Rbs.IndexOrder Rbs.IndexOverload
ruby -S bundle exec ruby test/method/index_order.rb
```

The replay uses the recorded before-and-after Ruby sources. The script checks that the literal receiver keeps the same result and events. The forced extraction reverses two events and changes the result with the same overload. It also asks Lean to reject a deliberately false observation. The complete external gate is `sh script/check_observations.sh`. See [bundle setup and comparisons](../../../docs/checker-comparison/README.md#repeat-the-checker-observations).

## Run one iteration

1. Pick a property with an observable consequence. State the Ruby and RBS fragment, the property to prove, the nearest way to break it, the assumptions and the test that will decide what to do next.
2. Start with a small runnable Ruby and RBS pair. Record the exact tools and versions, the relevant checker facts and CRuby's result. Keep the input types, checker acceptance, selected declaration and runtime behavior as separate observations. Include an ordinary control and a case that differs in the property being checked.
3. Define the declarative property in Lean. Implement an executable decision procedure where the inputs support it. Prove soundness and, where intended, completeness against that property. For rejected inputs, prove that the witness separates the types when the model can produce one. Preserve distinct results for malformed or unsupported evidence. Add no `sorry`, `admit` or custom axioms.
4. Exercise the extraction boundary. Reparse the source where the claim uses source facts. Check coverage, stable identities and duplicates before comparing rows. Test a deliberately missing or stale fact. Compare the Lean result with the external observations and shrink disagreements while preserving the observable difference. A disagreement may come from the specification, model, adapter or checker. Record what the reproducer establishes and leave unresolved causes open.
5. Register new model and replay checks in the applicable existing gate. Review theorem statements and assumptions as well as the audit. Run the focused replay and the core gate. Run the observation gate for changes to the checker corpus or adapters. If a gate cannot run, record the missing dependency and the exact check that remains.
6. Update `PLAN.md` with what changed, the remaining assumptions, the next action and its exit test. Record substantial findings and the reproducer in `EXPERIMENTS.md` or the linked feature notes. Explain any priority change.

## Hand evidence to a refactoring validator

Give the receiving agent the commit and replay command, the original and edited Ruby and RBS files, the model input and result, and the CRuby and checker observations. Name the theorem, its remaining premises and how call or declaration identities are matched. Identify the bad edit and the ordinary control. Ask the receiving agent to check that its extractor can establish those premises from the actual edit.
