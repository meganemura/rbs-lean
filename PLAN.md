# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Scarp and Steep agreed on 320 record and 196 scalar
pairs. Both accepted the crashing arithmetic example. Their agreement
does not settle the interpretation of optional keys. The standalone
scalar checker supplies witnesses, but record fields still only accept
the two base types.

**Next action.** Admit nonempty unions of scalar literals and base types
in record fields. Construct a witness for a failed key with a filler
satisfying every other source field. Relate the new field semantics to
the existing base-type decisions and keep their wire format working.

**Exit test.** Reject an optional key becoming required next to an
unrelated field whose only admitted value is a specific string literal.
Preserve that literal in the counterexample. Exercise narrowed unions,
nil and absent keys independently. Compare the same cases in the two
static checkers and replay the values in Ruby.

**Then decide.** If composition changes the known discrepancies, minimize
them. Otherwise consider intersections, whose empty members require
explicit reasoning about whether the source has any possible row.

## Route to a usable checker

1. Validate input. Account for key alignment, duplicate fields and unsupported
   shapes. A parser error must never count as evidence against subtyping.
2. Extend value types. For each new constructor, define membership and build
   a witness first. Require both directions of the decision theorem and a
   replayable counterexample before composing types.
3. Exercise real signatures. Translate a small RBS corpus, replay witnesses
   with Ruby, and compare independent checkers on identical inputs. Separate
   a disputed semantic choice from a bug in an adapter or a checker.
4. Protect proved behavior. Check the proofs and a small deterministic
   corpus in CI. Add generated cases and shrinking when exhaustive testing
   ceases to fit. Keep every minimized counterexample as a regression.

## Working agreement

At the start of a work session read the current decision. Take one item,
write the claim, likely failure and exit test before coding. After running
it, update the decision with the evidence, the next action and what moved
down the list. If an assumption fails, repair or narrow the claim before
adding scope. Record changes to the plan in Git. Keep detailed results in
[the experiment log](EXPERIMENTS.md).
