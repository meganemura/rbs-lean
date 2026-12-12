# Lean adoption plan

## Goal

Given two RBS types, return either a substitution justified by the model or
a concrete input that distinguishes them. A user must be able to reproduce
the observation in Ruby and see which assumptions the checker made.
The primary measure is which parts of this path are checked by Lean.

## Current decision

**What changed.** Given an expression type, Lean selects the first
alternative admitting the whole type and checks its result against
the consumer. The four local edits match the predicted write or
rollback. The comparison checks the same RBS bytes, but the argument
type and consumer requirement are still supplied by hand.

A preliminary probe with Tydy::SteepCalls showed contextual typing.
The argument node for the same literal 1 was typed 1 with the literal
clause first and Integer with the broad clause first. The local read
was Integer in both orders. The disjoint case left the call on a
broad local unresolved.

**Next action.** Derive argument evidence independently of the selected
call. Use literal syntax and, for a simple local, the environment
before the call. Compare identical Ruby bytes across declaration
orders. Record the argument and result types at the original spans
as observations only.

**Claim and risk.** Reading back a post-selection argument type can
make a comparison circular. Context-independent evidence must stay
fixed across permutations. For a local, rule out unsupported or
ambiguous bindings and check the point at which the type is obtained.

**Exit test.** Compare literal and local arguments for both orders
and a disjoint control. Hash the source and signature separately.
Check that the independent evidence stays fixed even when Steep's
argument type changes. Test missing, ambiguous and stale input.
Use neither the observed argument nor the result as prediction input.

**Then decide.** Define which additional expressions admit evidence
independent of the selected overload. Keep the accepted syntax small
until it can be validated against real edits.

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
