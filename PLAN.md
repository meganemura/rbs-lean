# RBS record verification plan

The question for each change is whether every row allowed by a caller's
contract satisfies the callee's contract. A missing key is observable with
`key?`, even when `[]` returns the same value as a present `nil`.

## How to review a change

1. Write the observation and excluded inputs down before changing the checker.
2. State it as a proposition, then prove the executable decision equivalent.
   Check the theorem dependencies for unfinished proofs.
3. Exercise the JSON adapter independently. Test an actual type checker on
   the same cases. Keep the smallest disagreeing example and its versions.
4. Record what the evidence changes about the next experiment here.
   A disagreement alone does not decide which semantics Ruby projects need.

See the [run instructions](README.md) for commands.

## First review • 2026-12-12

For one read-only `:id` key, Lean proves that the presence and nullability
checks are necessary and sufficient. Each rejection supplies a witness.
All 16 substitutions and seven malformed inputs passed the adapter tests.
Steep 2.1.0 with RBS 4.2.0 accepted three substitutions the model rejects.
Each has witness `{}`. Only the non-nullable required target makes the
difference immediately visible in arithmetic after a plain read.

One key cannot test field alignment or tell us whether a witness still
satisfies the source when other keys are required. Test that next.

## Second experiment • matching key sets

- Allow any positive number of distinct keys in either order, with the same
  declared keys on both sides. Reject unsupported shapes as input errors.
- Prove row inclusion equivalent to the decision and validate a concrete
  whole-row counterexample for each rejected pair.
- Compare all 256 two-key substitutions with Steep in addition to the
  original 16. Verify the oracle against independent examples and test
  field permutations.

## Later decisions

- For unequal key sets, first distinguish exact records from open records
  by testing a value with an extra key. Choose the contract explicitly.
- Add a second scalar type and literal unions, with examples for both
  accepted and rejected assignments, before considering nested records.
- Once the product of choices is impractical to enumerate, generate inputs
  and shrink discrepancies. Keep the small exhaustive suites as controls.
- Reuse the same corpus for another checker. Report compatibility with Steep
  separately from agreement with the model.
