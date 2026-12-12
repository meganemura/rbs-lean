# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** The fixture now obtains an argument independently
of the target declaration. Eight contextual checks show why that
matters. The same literal can have a different observed argument type
after a change of overload order. Widening a supplied domain cannot
select an earlier clause, but the selected result can change.

**Next action.** Given the argument domains before and after an edit,
check whether every modeled consumer that accepted the previous call
still accepts the new one. Distinguish this from checking the one
consumer present in a particular client.

**Claim and risk.** If both calls resolve, preserving every consumer
requires inclusion of the new selected result in the previous one.
A change of index alone need not break a call. A failed guarantee for
all consumers need not imply an actual edit must be refused.
Avoid treating an unresolved original call as evidence for a safe edit.

**Exit test.** Check both edit directions with a narrow consumer and a
union consumer. Test a later clause with the same or narrower result,
the loss of an overload and an unresolved original. Keep the actual
refactoring comparison and contextual controls.

**Then decide.** Revisit how to obtain consumer requirements independently
and how to distinguish guard effects, overload selection and contextual
expression typing. Keep broad source inference outside the proof.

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
