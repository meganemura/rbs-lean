# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The observation checker proves which of the three
contracts reject each supplied value. All three reject nil returned
by an enum reader, despite static agreement. A different nullable
reader illustrates why a passing sample cannot establish compatibility.

**Next action.** Derive a lower bound on a contract covering the
saved read domain and a finite set of observations. Check whether it
can fit the existing parameter. Keep all input contracts untouched.

**Claim and risk.** A single observation outside the parameter rules
out every unguarded contract that both covers that observation and
fits the parameter. A minimal domain covering the available evidence
does not bound future returns. Some observed values may never reach
a particular call.

**Exit test.** Show that nil rules out every such contract for String.
Check a nullable parameter, repeated observations and an unseen string
literal that still fits String. Separate a blocker inherent in the saved
domain from a blocker supplied by an observation. Keep the earlier
static and observed verdicts independently reproducible.

**Then decide.** If a parameter is the blocker, investigate a precisely
specified call guard or a changed consumer before expanding the value
language. Runtime collection and reachability stay outside the proof.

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
