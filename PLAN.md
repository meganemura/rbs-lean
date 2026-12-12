# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The saved enum fits String, while a single observed
nil rules out any contract covering that return and fitting String.
The live example reaches nil through a string-keyed update accepted
by both static checkers. Reader annotations alone cannot fix this call.

**Next action.** Compare an unguarded call with a conditional call on
one captured return. Check the parameter only when the captured value
is truthy. Treat skipping the call as a separate outcome. Preserve all
original reports and avoid changing application code.

**Claim and risk.** In the modeled fragment only nil is falsey. Prove
when a truthiness guard permits every admitted argument to fit the
parameter. A second read can change the value. Skipping a call can
change observable behavior. A check of arguments cannot by itself
justify introducing the guard as a refactoring.

**Exit test.** Show the guard removes the nil blocker for the status
and note domains. Retain an incompatible integer and test 0 and the
empty string against CRuby. Give a counterexample to reading twice.
Recheck the previous gates and live demo.

**Then decide.** Revisit the string-keyed writer overload and the
link between writer inputs and reader outputs. Keep reachability,
deserialization and full Ruby execution outside the proof until their
assumptions can be stated independently.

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
