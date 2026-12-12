# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Composing literal unions with records preserved the
known key-presence differences. Even when the source requires a specific
literal at another key, the whole witness passes independent replay.
Every scalar expression so far has an inhabitant. Integer & String
breaks that assumption.

**Next action.** Decide inclusion and emptiness for standalone scalar
intersections and unions. Prove that an empty source admits no value,
and that every negative answer still has an actual distinguishing
value. Keep the inhabited record fragment independent until empty
required fields, optional fields and nil have explicit semantics.

**Exit test.** Exercise overlapping and disjoint types, empty targets,
both sides empty and a nested union containing an empty branch. Check
the parsed RBS cases with Steep, Scarp and concrete RBS::Test witnesses.
Distinguish agreement on concrete values from static inference.

**Then decide.** Reduce any new static differences to small standalone
examples. If no new pattern appears, connect the emptiness decision
to record substitution and avoid vacuous counterexamples.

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
