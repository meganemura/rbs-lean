# Research goals

Build an independent, executable semantics for Ruby's RBS types in Lean 4. Use it as a proved test oracle to investigate what Steep, Scarp and RBS::Test accept, and to give refactoring validators a precise meaning for the type facts they rely on.

## What success looks like

- **A semantics and an executable oracle.** Start with scalar and literal types, unions, intersections, records and tuples. Extend to generics, interfaces, method types and overload selection. State the interpretation for each supported fragment and prove the executable checker agrees with it. Return a concrete separating witness when the model finds one. Explain when the input is outside the supported fragment.
- **Reproducible discrepancies.** Compare equivalent observations across Lean and existing tools on pinned versions. Use generated inputs and minimize discrepancies when useful. Keep a runnable Ruby and RBS regression, the relevant observed behavior and enough information to distinguish a specification question, an implementation defect and a modelling or extraction error.
- **Independent evidence about real code.** Check the translation from real signatures and Ruby source to model facts. Use project fixtures and representative Ruby applications to find gaps. Provide a repeatable way to run the oracle and add new cases.
- **Reusable evidence for edits.** Exchange small before-and-after examples with refactoring validators. Share the declaration identities, type facts, witnesses and applicability conditions that let a validator check the same property against its actual inputs. Type compatibility and Ruby behavior are separate proof obligations.

A finished fragment has a reviewed specification, an audited proof connecting it to the executable decision, a passing example and a failing or unsupported example. When the claim uses external behavior, the evidence also includes a reproducible observation. Coverage and remaining extraction assumptions stay visible.

The [plan](../PLAN.md) holds the current priority and next exit test. The [experiment log](../EXPERIMENTS.md) holds findings. The [repository skill](../.agents/skills/rbs-lean-verification/SKILL.md) gives the procedure for reproducing and extending this work.
