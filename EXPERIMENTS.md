# Record experiments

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

## Second review • 2026-12-12

The checker now handles nonempty matching key sets. Lean proves order
invariance, decision equivalence and validity of the whole-row witness.
The latter two results use the assumption that each key determines one pair
of field types. The adapter tests exercised 273 valid inputs, including a
five-key case, and 13 malformed inputs.

With Steep 2.1.0, RBS 4.2.0 and Prism 2.1.0, all the differences had the
same direction. Steep accepted three more substitutions out of 16 for one
key and 63 more out of 256 for two. The second count follows from the first
if choices are independent (12² − 9² = 63). The same key-presence distinction
accounts for these differences.

Filling other keys with zero is sound because every field in this model
admits zero. Before adding strings, replace zero with a value admitted by
the source field and prove that the construction works. An empty type would
need a separate argument. Keep exhaustive tests for this finite fragment.

## Third review • 2026-12-12

The executable verdict now checks consistency on aligned fields. The
conflicting-field example in `test/Validation.lean` shows why a witness
for one entry alone can be invalid for the entire source.

At the wire boundary, send two source declarations of x, optional then
required, to a required target. Keep the value type Integer throughout.
The original reader returned true. Reversing the source entries produced
a missing-key witness. Both requests should fail as ambiguous input.
This moved duplicate detection ahead of extending the value types.

## Fourth review • 2026-12-12

Checking the raw request for duplicate object names fixed both orderings,
including escape-equivalent names. The stream continued with a valid case.
The CLI passed 274 valid inputs and 20 malformed inputs. Steep disagreements
stayed at 3 of 16 and 63 of 256. This is a tested adapter safeguard.
The next gap is the link between two input maps and the list that Lean
validates. Prove that link before adding more field types.

## Fifth review • 2026-12-12

The alignment proof covers each key exactly once with both declared
types. The decision and witness theorems now start with separate maps.
The CLI uses this proof to avoid a second consistency pass over the pairs.
All six Lean alignment examples passed, including removing either key,
changing case, and reversing insertion order. The original 274 valid and
20 invalid requests passed. Steep differences stayed at 3/16 and 63/256.
The decoder and serialization still need tests outside that proof.

A probe of RBS::Test 4.2.0 accepted an explicit nil at an optional Integer
and even a present string. The parser put id in optional_fields. This
makes a second scalar and direct value comparison the next useful test.

## Sixth review • 2026-12-12

The new String scalar invalidated the old zero filler. Each source type
now supplies an accepted sample. Lean proves that changing one coordinate
of any accepted source row to a failing observation gives a counterexample.
The CLI checks covered 4,164 substitutions and controls and 22 malformed
requests. The Steep matrix found three more disagreements in the 48 extra
one-key pairs. All three involve an optional String becoming required.

Comparing concrete values exposed a separate issue. RBS::Test 4.2.0
accepted 8/32 values that the model rejects. The parser preserved optional
keys. Six of these eight are present optional fields with incompatible
values, so the meaning of a missing key cannot explain them. The other
two involve missing required nullable keys. Argument hooks independently
confirmed all three patterns. Keep these as observations under pinned
versions. Next reduce the 63 two-key Steep differences automatically
and rerun the reduced programs before extending the type language.

## Seventh review • 2026-12-12

Deleting one key on both sides and rechecking each candidate reduced all
63 two-key Steep differences to one-key cases. The six distinct results
are three type pairs times two key spellings. Rerunning Steep with real
method bodies still accepted them. CRuby raised on nil arithmetic in two
cases and observed missing keys in four. The stand-alone example also
passed Steep and failed when run with the empty hash. No evidence of a
two-key interaction appeared. These counts describe this finite matrix.

A stable reduced corpus now makes it possible to check the whole path
on every change. Prioritize reproducible checks over more constructors
until changes to the proof boundary and the observed differences can be
detected automatically.

## Eighth review • 2026-12-12

The core suite audited 272 kernel declarations, including private helpers.
In a temporary checkout a proof hole, an extra axiom and a theorem using
it were all reported. A changed CLI diagnostic also failed at its first
affected request. The normal suite checked 4,164 valid and 22 malformed
inputs and the Lean examples.

A separate locked bundle reproduced 63 two-key disagreements, the six
reductions, the eight runtime differences, the hooks and the arithmetic
failure after a clean Steep check. Removing the negative control, moving
one diagnostic to another case without changing the total and flipping
one runtime verdict each broke the corresponding check. These tests
protect observations. They do not prove that any implementation matches
the intended language specification.

The next useful challenge is distinguishing a finite union of literals
from a whole scalar type. A single fixed sample can no longer suffice.

## Ninth review • 2026-12-12

A fixed sample is insufficient for scalar inclusion. Both 0 and 1 fit
the union 0 | 1, but Integer also contains 2. The new proof constructs
a representative beyond the target literals and shows why it suffices
for the entire base type. The checker produced 3 against 0 | 1 | 2 and
"ss" against "" | "s". The core suite now audits 403 declarations and
tests seven extra valid and 27 invalid scalar requests.

An independent RBS parser and runtime replay confirmed all 125 witnesses
among 196 ordered pairs. Steep accepted the same 71 calls as Lean in this
matrix. Reordering and repetition introduced no new discrepancy. The
adapter boundary still assumes core class names. Before embedding unions
inside records, use the same Ruby and RBS files to compare another checker
and test whether agreement between implementations conceals known gaps.

## Tenth review • 2026-12-12

On identical generated files, Scarp 0.1.0 agreed with Steep 2.1.0 on
320 record calls and 196 scalar calls. It also agreed on the projected
and instrumented cases during reduction. An empty diagnostics file failed
the negative control. Both implementations accepted the stand-alone
program in which CRuby raised NoMethodError on nil + 1.

The shared discrepancy with Lean survived a second implementation. Scarp
targets Steep compatibility, so this is evidence of compatibility on the
corpus, not an independent resolution of the semantics. Next test whether
a constrained value at a second key changes which witnesses are feasible.

## Eleventh review • 2026-12-12

A scalar sample alone can satisfy the target while another member
of the same union violates it. The new probe theorem handles this
case. The same proof supplies valid values for all unrelated keys,
and the original base-type decision is a corollary. The core tests
add 2,048 single- and two-key substitutions and eight malformed inputs.

In 256 calls with a fixed kind of "book", every one of 211 witnesses
kept that literal and distinguished the source from the target when
key presence was checked explicitly. Steep and Scarp accepted 15 of
these substitutions. RBS::Test accepted 130 target rows. The per-case
baselines matched the earlier key-presence patterns. Real RBS parsing
and replay are still outside the proof.

No new discrepancy needed reduction here. An intersection can denote
no values, making it impossible to fill a required, non-nullable key.
Prove emptiness on scalar expressions before using it inside records.

## Twelfth review • 2026-12-12

For arbitrary nested intersections and unions the checker partitions
values by base type and equality to each listed literal. This avoids
distributive expansion. The proof covers the empty source, both empty
and disjoint scalar types. RBS::Test confirmed all 186 witnesses in
324 calls. Both static checkers rejected 33 inclusions accepted by
the model. Twenty sources were empty and thirteen were inhabited.

Deleting operands and checking 391 calls including the control retained
a small inhabited case. String intersected with ("s" or 1) can supply
only "s". Both checkers rejected passing it to a method taking "s".
The actual argument hook accepted "s" and rejected 1 and "other".
This is conservative static rejection in the tested fragment. It is
not evidence of a runtime failure.

A recovered reader can have a similarly narrow literal domain or a
nullable result. Prioritize real generated RBS, where the provenance
and validity of that domain matter to refactoring clients.

## Thirteenth review • 2026-12-12

Can a saved read domain justify a call to a typed method? Lean checks
the equivalence between the three inclusion decisions and the domain
specification. A failed parameter check after exact agreement has a
witness in both read domains. The adapter extracts a signature from each
file, checks the saved read and records all three input digests.

The core audit includes 57 reader declarations. The observation suite
passed eight CLI comparisons and 45 unsupported inputs. Changing the
generated enum alone lost "shipped". Changing only nullability in the
facts exposed nil in the reverse direction. A second owner, alias or
visibility change had to be rejected before comparison.

In the complete shop snapshot, 19 of 39 persisted attributes across
six models had supported types. All 19 agreed with generated RBS.
Five fit the example String parameter. Fourteen failed with nil (6)
or 0 (8). The other 20 comprised eight TimeWithZone, two Date, four
model-specific IDs, two Money and four unknown read types.
The small in-tree fixture keeps the relevant declarations for three
attributes. The optional coverage script repeats the wider measurement.

A separate Rails 8.1.4.1 experiment exposed a stronger limitation.
A persisted order assigned nil returned nil for status. Even a reloaded,
unchanged order returned nil when SQLite held a non-null value outside
the enum. The two artifacts agree on a domain that excludes this result.
Prioritize checking observed values against the unchanged contracts
before adding further nominal types.

## Fourteenth review • 2026-12-12

Observed returns now have a separate decision. Lean proves exact
membership of every failed contract for any modeled value. If the
static comparison succeeds, all three contracts accept the observation
if and only if the saved facts do. A concrete nullable reader shows
that one successful sample does not imply static compatibility.

The independent CLI corpus checked 875 observations across 125 triples
and twelve input errors. The adapter checked five batches and thirteen
unsupported inputs. Distinct observations with identical nil values
remained distinct. Missing values and repeated IDs failed closed.

For the status reader, the saved enum, generated RBS and String
parameter all accepted "paid". All three rejected nil in the new,
assigned and persisted out-of-enum observations. The static comparison
remained successful. For note, a string sample passed while the static
comparison failed. Its possible nil fails only the parameter.

A failing observation raises a more useful question than whether the
artifacts should be widened. Can any return contract covering that value
fit the same parameter? A negative answer would point to the condition
required at the call boundary.

## Fifteenth review • 2026-12-12

For an unguarded call, can any candidate contract cover the saved
domain and all observations while fitting the parameter? Lean proves
the smallest candidate is the union of the saved domain and observed
values. It proves existence over arbitrary return predicates exactly
when the saved domain fits and the parameter accepts every observation.
This avoids expanding a union in the executable.

The live status reader still yields three nil observations. Each alone
rules out any contract covering that value for a String parameter.
The direct saved-domain comparison succeeds. A nullable String parameter
admits the lower bound. An unseen string also fits String despite failing
the saved enum. A note sampled only at a string still fails by its saved
nullability. Narrowing or broadening the generated signature independently
leaves those conclusions unchanged.

Ten adapter batches and thirteen malformed inputs covered these cases.
The live refactoring demo replayed the certificate and the same three
exceptions before and after the split. A string-keyed update can reach
the unmapped enum state via an untyped overload in the generated writer.
A type-only fix to the reader cannot justify passing nil to String.
The remaining question is which values actually reach the consumer.

## Sixteenth review • 2026-12-12

A conditional call on one captured value avoids forwarding nil in this
fragment. Lean checks all forwarded values in the lower bound. The proof
requires a successful read within that bound. For a stateful reader,
repeating the read after a truthy result selects the same argument and
leaves the same state exactly when that second read returns the same
value without changing the state.

Fourteen CLI batches retained the original results and checked the
conditional scenario. In the live demo both method versions received
"paid" and skipped three nil calls under the guard. The original calls
still raised three exceptions. The guard changes observable behavior.

The CRuby controls cover 25 pairs. Zero and the empty string are truthy.
After "paid", a second read may yield nil. Even two equal results can
differ in read counts or object identity. The scalar proof abstracts
identity away. Duplicating a mutable literal during local inlining is a
related example where that distinction matters.

The next question is how the reader can produce nil after a write.
The string-keyed overload and the narrow keyword control supply a pair
of concrete contracts for studying this source of failures.

## Seventeenth review • 2026-12-12

Model one successful string write to an identity-mapped enum. Known
labels decode to themselves and all other strings decode to nil.
The universal string writer is consistent exactly when the reader
admits every label and nil. One fresh unknown and all known labels
suffice, including when "unmapped" itself names a label. Lean also
checks finite literal writers and proves each reported counterexample.

The CLI checked 896 transitions and thirteen bad inputs. Four adapter
comparisons and thirteen negative controls cover both overloads.
A nullable reader resolves the unknown-label case. It still fails
when a known label is missing. An independent change to the label set
also caused the keyword writer to fail.

With complete generated shop signatures both static checkers accepted
the string-key write and rejected the keyword control. The live shop
verified the identity mapping and successfully stored and reloaded
"shipped" by keyword and "pending" by string key. The generated
string-key projection produced "unmapped" and a nil read. The same
transition was observed in Rails. The shop CI job repeats the full
comparison and live refactoring example.

This is conditional on the successful transition, one explicit string
value, a finite set of non-null string labels and the assumed decoder.
The data source alone cannot establish these conditions. Allowing nil
in a generated reader may repair the transition while exposing a new
incompatibility with a String consumer. Check that composition next.

## Eighteenth review • 2026-12-12

The write-to-call decision quantifies over every intermediate predicate
on modeled returns. A failed check supplies a write admitted under its
writer form, a forwarded decoded value and a rejection at the parameter.
The generated reader check and the direct path are retained separately.

For a String argument, the keyword path passes. A string key admits
"unmapped", which decodes to nil. Making the reader nullable fixes
the write-to-reader transition but does not change the path verdict.
Making the parameter nullable permits that path even if the reader is
still too narrow. Restricting the parameter to "pending" and "paid"
rejects "shipped" through the truthiness guard. Four adapter comparisons
and two unsupported cases passed. The live shop reused the same input
digests, producer witness and consumer as the individual checks.

These examples address a consumer input. For general method substitution,
the permitted return can depend on which argument was passed. A method
with its overload results swapped can have the right unions of inputs and
outputs and still violate that relation. Study correlated contracts next.

## Nineteenth review • 2026-12-12

Unary method substitution needs the relation between each argument
and its possible successful results. The model preserves required
arguments and narrows permitted results at each such argument.
Lean proves a complete finite partition over nil and all integers and
strings, the validity of distinguishing calls, transitivity and ordinary
variance for one signature. Both input and output partitions reuse the
literal representative theorem from the intersection work.

In both complete core/process.rbs files, three singleton methods gained
a correlated String-to-String alternative in RBS 4.3.0. The new contracts
substitute for 4.2.0. The reverse loses the empty string argument.
Flattening input and output unions or swapping the results admits a
string result at argument 0. These are signature observations only.
No Process method was called.

The core passed 2,304 comparisons and ten invalid inputs. The adapter
passed twenty comparisons and eighteen unsupported declarations.
An implicit setter from attr_writer or attr_accessor initially escaped
the duplicate check because RBS stores only the attribute base name.
Both collisions now fail, while a separate attr_reader is allowed.
The bundled test uses full 4.2.0 declarations and checked-in excerpts
of 4.3.0. An additional local run verified the full files by digest
and matched each selected declaration. The prior live demo still passed.

The model takes a union of results at overlapping inputs. The observed
Process overloads are disjoint, so they cannot validate this choice.
The next experiment should vary only the order at overlapping inputs.

## Twentieth review • 2026-12-12

A literal overload for 1 returning String and a general Integer overload
returning Integer overlap at 1. With that literal, both static checkers
accepted only the consumer of the first alternative's result. A variable
declared Integer followed the general alternative in both orders.
Disjoint alternatives for 1 and 2 kept the same literal results.

Lean proves invariance of the union policy under permutations.
For a supported argument, adding a singleton pair is substitutable
exactly when the original relation admits that pair. The sixteen pairs
across the two orders and the disjoint controls agreed with RBS::Test.
Both possible results for 1 were accepted under either overlapping order.

In separate client files the predicted String led to 7.upcase and the
predicted Integer led to "example".bit_length. Both failed with
NoMethodError after a successful runtime check of the external call.
The body supplying that result was outside the static checks. The
negative-control diagnostics were confined to the dedicated probe.
A first-match policy for concrete arguments can test a different
question from the current relation. Keep both policies explicit.

## Twenty-first review • 2026-12-12

The decision now accepts separate union or first-match policies for
each contract. The shared representative proof covers all four pairs.
For a fixed argument, the first result is always a permitted union
result. The reverse inclusion holds for all arguments exactly when
every modeled consumer prepared for the first result can accept all
permitted results. On failure the selected clause's own output type is
a concrete rejecting consumer.

The core checked 11,520 substitutions including the original default,
plus fifteen input errors. Both versions of all three disjoint Process
declarations passed the trust check. Both orders of overlapping Choice
failed. The literal-first witness was 1 returning 0. The integer-first
witness was 1 returning the empty string. The runtime hook accepted
each witness, then the respective client raised NoMethodError.
A broader first result can make the comparison safe despite overlap.

The selection rule consumes a value. A static checker can distinguish
the literal 1 from a local typed Integer holding 1. Supply the argument
type explicitly in the next experiment and test the resulting predictions
against the local edits.

## Twenty-second review • 2026-12-12

A supplied expression type selects the first clause that accepts
its whole domain. Lean proves selection, position, absence of a match,
agreement with exact-value selection at scalar literals, acceptance
of every selected result and validity of negative result witnesses.

The core compared 4,800 static calls and six malformed requests.
The adapter exercised five supported queries and two unsupported
types. In the overlap experiment, 24 consumer predictions matched
the diagnostics of both static checkers, including the unmatched
broad input under disjoint literal clauses.

The local edit experiment supplied literal 1 or Integer by hand
and checked the RBS digest on each prediction. Both constrained edits
were rolled back. Both edits returning the union were written.
The original and proposed clients retained all eight Ruby outcomes.
Predicting this fixture from the chosen input types does not verify
how an expression acquired its type. Observe that step directly next.

## Twenty-third review • 2026-12-12

The Ruby source was fixed while the Choice declarations were reversed.
Steep assigned type 1 to the literal in literal-first order and Integer
in integer-first order. Reusing this node type to select the clause
would risk consuming the result of selection as evidence.

The fixture now extracts the integer from syntax. For the local it
checks the original prefix in isolation, replacing the call with nil
and removing the method declaration. This yields Integer regardless
of the declaration used later. The test records source and signature
hashes, character spans, supplied argument and contextual observations.

Eight calls across four signatures matched the predictions. The
disjoint controls found no matching clause for the broad local.
Seven malformed or stale examples were rejected. Both constrained
edits rolled back, both unconstrained edits were written, and all
eight concrete Ruby outcomes were preserved. Consumer requirements
are still supplied explicitly. The experiment uses a small fixed
syntax and makes no general claim about type inference.

Lean proves that widening the input cannot move a successful selection
earlier. An input with no match cannot gain one by widening. A later
clause can change the result, raising the question of which consumer
contracts would be affected.

## Twenty-fourth review • 2026-12-12

Checking a particular consumer and preserving all previous consumers
can give different answers. The original selected result itself is a
valid consumer and the strongest requirement among them. The proof
checks that requirement after the edit. It rejects a lost overload and
separates the absence of any original match from a preservation claim.

The independent corpus checked 4,800 edits against all relevant consumer
types and five malformed inputs. The Lean examples also move to a
later clause with equal or narrower results. Both preserve all prior
consumers. The CLI checks both directions of the Choice edit, a stable
case, a lost overload and an unresolved baseline.

In four actual edits, the universal checks produced 0 after extraction
or "s" after inlining. The two clients allowing the union still passed
and the CLI wrote their changes. The two constrained clients triggered
rollbacks. The requirements of these actual clients are still fixture
assumptions. A downstream call with an explicitly declared parameter
can test how to extract a client requirement independently.

## Tuple substitution under mutation

[The experiment](TUPLES.md) joins exact-length inclusion with an explicit
in-bounds write check. In 24,642 small comparisons the decision matched
an independent enumeration. Each failing update was checked on every
representative source value for its shape. The Lean proof covers any
admitted source value.

Among 144 calls Steep and Scarp accepted 21. All agreed with snapshot
inclusion. Nine allowed a write that broke the source type. CRuby reproduced
the failure on the generated witness, and RBS::Test observed the mutated
argument when reporting the error. Writes to nonzero indices also broke
the original return contracts of fresh gcdlcm and partition results.
This is an aliasing risk under a mutable interpretation. Investigate actual
method effects before rejecting specific calls to read-only consumers.

## Twenty-fifth review • 2026-12-12

A nested call provides a declared consumer. The adapter retrieves both
receiver types by parameter position and records the corresponding
Ruby and RBS spans. A literal comes from Prism. For a fresh local,
a separate Steep project sees only a decimal assignment and a nil
expression. The producer declarations, enclosing client and downstream
method are absent from this typing query.

The existing static call proof sufficed for the extracted domains.
Six predictions matched the diagnostics of both Steep and Scarp.
Only the four valid initial clients entered the edit test. A String
sink rejected extraction and an Integer sink rejected inlining. Both
edits were written for the union. A control changed both parameter
positions, variable names and method selectors. All 28 malformed or
unsupported examples were rejected.

The Ruby extraction and the isolated typing query remain trusted.
A direct receiver is easy to identify. Once it has been copied,
reassigning the source variable can separate the two references.
Track the value at copy time before extending receiver lookup.

## Twenty-sixth review • 2026-12-12

The executable tracks references at the moment each local copy runs.
Specialize execution to bounded parameter positions, then map positions
to arbitrary initial values. Lean proves that mapping commutes with
execution. Taking the position numbers themselves as initial values
proves the converse. This also identifies unbound reads independently
of the argument values. A separate Ruby evaluator compared 3,281
requests and checked recovery after 10 malformed requests.

Saving a sink before or after rebinding changed its origin from the
second to the third parameter. With String and Integer consumers only
the first order accepted the String result. Both orders passed when
the two sinks had the same type. All four predictions matched Steep
and Scarp. Six CRuby object identity checks included distinct objects
of the same class and an initially shared reference. A further case
copied both receivers and used a separate integer binding. Eight
unsupported bodies were rejected.

A matching type can conceal a different receiver. Compare the position
lists across a proposed edit next. The proof assumes the local-copy
program accurately represents the Ruby source. It says nothing about
the contents of a referenced object after a mutation.

## Twenty-seventh review • 2026-12-12

The origin edit check compares ordered reads after two local-copy
prefixes. It requires resolution on both sides. In Lean, assigning
distinct position labels to the initial arguments gives a witness
whenever the position lists differ. On the saved-receiver fixture
the executions agree exactly when the second and third arguments
agree. The reference evaluator matched 5,184 program pairs and the
CLI recovered from five malformed requests.

The proposed inlines were checked with both Steep and Scarp and
compared on seven pairs of CRuby executions. Both equal-typed receivers
passed the static checks, yet distinct objects exposed the changed
target. The actual editing command wrote the direct inline and refused
three edits with an intervening assignment. This also excluded
`sink = sink`, which preserves both references. The pinned integration
checkout and the current local checkout gave the same four outcomes.

Keep the proof scoped to the ordered reads. A positional argument and
a keyword can carry the same object but bind different parameters.
Check the receiving slots and default selection next.

## Twenty-eighth review • 2026-12-12

[The binding experiment](BINDINGS.md) ties a positional argument and
a named keyword to the actual RBS declaration. Lean checks bound values
and distinguishes omission from explicit supply. Even identical final
values can hide a different default path. The CLI agreed with a separate
evaluator on 30,976 comparisons and recovered from nine malformed inputs.
The adapter rejected 19 unsupported inputs. Both static checkers
accepted the shorthand, the explicit keyword and the positional call.

With frozen string literals, two versions of the editing command
reported checked writes. The older one dropped the label. CRuby exposed
the change from "tea" to "none" and the two argument values at method
entry matched the Lean witness. The fixed version retained the keyword
and both values. Without the directive, string allocation concerns
blocked both edits. These runs check specific invocations only.

Compare the full accepted call domains of two signatures next. A keyword
rename and a change in optionality deserve separate witnesses even when
the types of all supplied values remain equal.

## Twenty-ninth review • 2026-12-12

A contract with a positional and keyword parameter needs a label check
even when that keyword is optional. Reusing the record inclusion proof
also distinguishes omitted inputs from explicit nil. In Lean, checking
all calls and permitted results reduces to checking the label, both
parameters and the return. The concrete binding checker agrees with
RBS call admission under the additional premise that all defaults fit
their declared domains. A Lean example shows why the premise matters.

The executable agreed with 22,500 generated comparisons. RBS::Test
replayed eight witnesses. Steep and Scarp accepted all eight original
calls and rejected each replacement at the expected location. The shop
test reproduced a difference beyond this guarantee. Two compatible
payable declarations admitted the same tax inputs, yet adding a tax
of 20 to a price of 200 produced 220 in one method and 200 in the other.
Requiring the keyword, rejecting nil and changing its label each gave
a witness on the actual Invoice signature.

Use this distinction to choose a small computation model next. The
observations suggest an arithmetic fragment with an optional tax and
literal defaults. The signature check alone cannot answer whether two
implementations compute the same result.

## Thirtieth review • 2026-12-12

[The arithmetic experiment](ARITHMETIC.md) distinguishes two methods
that passed both directions of the signature comparison. The checker
translated the two shop implementations and returned payable(0, tax: 1).
CRuby returned 1 and 0. RBS::Test accepted both calls and returns.

Structural induction showed that one positional coefficient works
across all keyword states. Five probes determine agreement for all
integer inputs. Each has a pair of expressions that differ on just
that probe within the set. The input representation is in one-to-one
correspondence with the calls admitted by the signature model.

The independent evaluator compared 7,744 pairs and exercised all
five kinds of witnesses. The adapter replayed the five differences
and 40 equal-result cases, including negative and large integers.
It rejected 32 unsupported inputs. Parsing and the behavior of
ordinary integer addition remain trusted. Extend the proof to a
fresh pure local next and compare the actual editing output.

## Thirty-first review • 2026-12-12

[ArithmeticLocal](Rbs/ArithmeticLocal.lean) separates a saved value
from the expression that computes it. Replacing reads by the initializer
preserves the result for the restricted, pure arithmetic language.
The checker now covers a single fresh binding. The independent
comparison covered 11,664 pairs and 21 invalid requests. Twelve
additional unsupported Ruby bodies were rejected.

The pinned shop integration extracted the Invoice tax expression and
inlined the resulting local. Both actual outputs passed the proof
issuer and verifier. The extraction reproduced [Payable.lean](test/Payable.lean)
byte for byte. Twelve CRuby inputs agreed across all three versions.
Changing the initializer to use a fallback of 1 still passed Steep
and Scarp. Lean identified payable(0) and CRuby returned 0 and 1.
The old proof file failed verification against the changed source.

This result depends on the restricted syntax and the interpretation of
integer addition. An adjacent shop method returns nil on negative
inputs. Check that conditional guarantee before trying to prove the
safety of a caller that relies on a non-nil price.

## Thirty-second review • 2026-12-12

[Piecewise integer returns](PIECEWISE.md) cover the shop's Discount
method. Comparisons with zero select one branch per input sign.
Two probes on each half-line and zero suffice for all integer inputs.
A separate theorem determines the nil-producing signs exactly.
The independent evaluator checked 9,025 comparisons and 11 invalid
requests. The adapter rejected 22 unsupported inputs and replayed
21 CRuby pairs including inputs far beyond the five probes.

The actual method produces nil only on negative inputs. The shop replay
confirmed a changed result at zero and a separate change at −1. A
client returning early on negative inputs then calling bit_length
succeeded at zero with the original body and failed with the first
mutation. Steep and Scarp flagged the same use site for both and for
a third implementation that never returns nil.

The caller condition was supplied by the fixture, and the proof
assumes the selected implementation runs. Extract the guard and
test how an override affects that assumption next.

## Thirty-third review • 2026-12-12

[GuardedPrice](Rbs/GuardedPrice.lean) identifies a failing implementation
and an input that reaches it, or proves that every supplied implementation
returns an Integer at every reached call. The independent CLI test covered
3,504 combinations of guards and ordered lists of one to three methods,
including duplicate methods. Seven malformed requests and 31 unsupported
Ruby or RBS variants were rejected.

The original shop method passed the extracted nonnegative guard. Adding
a direct subclass with the same signature produced a witness at zero.
In the [isolated fixture](test/method/guarded_price.rb), 20 CRuby traces
confirmed the actual method owner or the absence of a call. Zero reached
Seasonal and triggered a missing bit_length on nil. The positive guard
skipped that call. Both Steep and Scarp reported the same possible missing
method under both guards.

The theorem explicitly assumes coverage of runtime dispatch. Extraction
also requires that the amount reaches the call unchanged. The parallel
array experiment showed how clearing an array invalidates a length check.
Test whether a local copy of a checked amount survives reassignment of
the original, and whether checking the wrong value yields a counterexample.

## Thirty-fourth review • 2026-12-12

[GuardedCopies](Rbs/GuardedCopies.lean) connects the parameter origin
proof to the guarded caller. It constructs a full integer input vector
for each reported failure. The independent evaluator covered 2,688
combinations of guards, ordered method pairs and copy sequences. The
checker rejected 11 malformed requests and the adapter rejected eight
unsupported caller changes.

In the original shop, n = 0 and other = −1 reached the call after
saving n and overwriting it with other. Passing the saved value
succeeded. Passing n raised a missing method on nil. Setting both
inputs to zero hid the difference. Fifty CRuby traces in the isolated
test verified the forwarded argument or the absence of a call. Steep
and Scarp warned on both versions.

The proof assumes independent Integer inputs and a fixed set of supplied
implementations. The receiver currently cannot participate in copies.
Follow the receiver to its original parameter next, then check the
candidate set associated with that origin.

## Thirty-fifth review • 2026-12-12

[GuardedReceiver](Rbs/GuardedReceiver.lean) separates the identity of
the selected input from the assumption that the supplied implementations
cover dynamic dispatch. The independent evaluator checked 2,240
combinations of receiver copies, Integer copies and method groups.
The CLI rejected 14 malformed requests. The adapter rejected eight
unsupported cases including a missing receiver root.

The original shop Discount returned 0 on a saved receiver at zero.
Special, with the same price signature, returned nil on a rebound
receiver. Six CRuby traces confirmed both the actual object and
method owner or an early return. Both static checkers warned at both
uses. The [RBS CLI comparison](PIECEWISE.md#which-receiver-reaches-the-call)
shows another reason to identify owners. Two methods named run_diff
in RBS 4.3.0 take different numbers of arguments.

An omitted Seasonal subclass broke the saved call even though the
receiver origin was correct. Including the subclass produced a witness.
This negative control demonstrates the coverage assumption directly.
Next check all lookup paths in an explicitly supplied inheritance tree,
while retaining the assumption that the runtime receiver belongs to it.

## Thirty-sixth review • 2026-12-12

[PriceLookup](Rbs/PriceLookup.lean) checks the complete represented
subtree and returns the nearest implementation owner for each receiver.
The independent evaluator checked 576 input hierarchies and target
combinations, including siblings and separate trees. Fourteen malformed
requests and twelve unsupported Ruby or RBS cases were rejected.

CRuby agreed on owner and result across 24 receiver checks in twelve
subtrees. The shop replay reproduced an inherited failure on Holiday
at zero and identified Seasonal as its owner. The negative control with
an omitted Seasonal class still fails at runtime. Discovery of all
runtime receivers remains an explicit assumption.

A real RBS hierarchy shows another limit of an owner-based answer.
The six subclasses of RBS::Environment::SingleEntry in RBS 4.2.0
inherit the same name reader. Its declared return type depends on
a class type parameter. Check the substitution next.

## Thirty-seventh review • 2026-12-12

[GenericReader](GENERIC_READERS.md) checks the formal position and
actual argument of an inherited reader. The CLI passed 1,698
substitutions, one owner mismatch and twelve malformed requests.
The source adapter rejected five changes to the Ruby inventory.

In RBS 4.2.0 all six subclasses of SingleEntry inherited both name and
decl. All twelve predictions matched RBS::DefinitionBuilder on owner
and type. The environment yielded 957 entries, including one temporary
module alias. CRuby and RBS::Test agreed on 1,914 reads.

Projecting D instead of N for GlobalEntry#name preserved the owner
but chose a declaration type that rejected the symbol. A separate
control passed a string to the constructor and read back that string.
The model relies on the declared layout and conforming instances.
Next compare a coordinated type parameter reorder with a partial edit.

## Thirty-eighth review • 2026-12-12

[ReaderSwap](GENERIC_READERS.md#reordering-the-two-type-parameters)
checks a simultaneous reversal of two formals and each child's actual
arguments. The CLI passed 108 permutations and eleven invalid inputs.
Eleven signature snapshots yielded 132 checks of owner and instantiated
return type against RBS::DefinitionBuilder. The installed RBS 4.2.0
signatures were unchanged.

Swapping all six pairs preserved the twelve reader results. Each
individual omission changed both results for the skipped child.
In the equal-argument control the complete and incomplete edits produced
byte-identical files. The concrete result types were preserved either
way. Only the recorded swap works for all possible arguments.

The generator supplies the argument origins. The same output cannot
authenticate an edit history. A verifier taking actual before and after
files should expose ambiguous histories while still checking the
concrete property.

## Thirty-ninth review • 2026-12-12

[File replay](GENERIC_READERS.md#rechecking-files-and-proof-scope)
checks all 64 permitted output variants against an actual pair of
signature files. It independently compares the resolved reader types
and the order choices each pair admits. Lean returned every compatible
order in 108 projections and rejected an unrelated change.

A concrete proof of the equal-argument control replayed on both
byte-identical outputs. The check reported GlobalEntry as ambiguous.
The omission record failed the all-arguments criterion while preserving
the concrete types. The coordinated operation reproduced the committed
[proof file](test/SingleEntryProof.lean). Changed inputs, contradictory
orders, altered proofs and a scope mismatch failed verification.

The current verifier trusts Ruby to discover the seven pairs of source
spans, reassemble the edited files and compare unmodified text. The
enumeration cost doubles per additional use site. Check how much of
that boundary a per-site check can cover before expanding the corpus.

## Fortieth review • 2026-12-12

[SwapSites](GENERIC_READERS.md#checking-source-edits-one-site-at-a-time)
proves that per-site choices recover exactly the histories that produce
the same complete text under enumeration. The production path scans
sites in order. The whole-file enumerator now runs only in the test.

Both methods agreed for all 128 operation histories across the two
starting files. The ordinary case yielded 64 distinct outputs and the
equal-argument control yielded 32. The real-file test rejected 22
unsupported changes. A separate CLI test covered 16 histories with
Unicode, CRLF and delimiter collisions, eleven rejected changes and
six malformed requests.

The verifier now delegates exact reconstruction and matching of the
surrounding text to Lean. It still relies on RBS for the original slot
boundaries, class names and type resolution. Generated proof files
continue to cover the two reader types and the optional operation.
Source checking runs when the verifier binds the proofs to the files.

There is also a behavioral assumption separate from type substitution.
A declaration for an inherited reader does not establish which value
the constructor stored. Check that link in the actual SingleEntry
implementation next.

## Forty-first review • 2026-12-12

[KeywordReaders](ENTRY_CONSTRUCTION.md) traces required keyword values
through a constructor's direct field assignments. Returning each
keyword's own value for every input and keyword order is equivalent to
matching the reader names against the computed source names. The CLI
checked 972 routes, three invalid calls and eleven malformed layouts.

RBS 4.2.0's SingleEntry family yielded 2,871 checked keyword values.
Reconstructing each object in all six keyword orders made 5,742 calls.
All 17,226 returned values preserved identity and passed the instantiated
result type check. One additional module alias supplied the otherwise
missing sixth subclass.

In the isolated mutation, writing decl into the name field failed on a
valid GlobalEntry input. Giving both keywords the same object hid the
difference. An invalid string passed through the original constructor
unchanged and failed the Symbol check. Input conformance, value routing
and return type compatibility are separate obligations. The reader
theorem still assumes that the input type implies the result type.
Check that premise using instantiated type arguments next.

## Forty-second review • 2026-12-12

[ConstructedReader](ENTRY_CONSTRUCTION.md#when-a-type-check-misses-the-wrong-object)
connects direct keyword assignments with the instantiated types of
SingleEntry's name and decl. Given an admitted source, equal actual type
arguments guarantee result conformance for every interpretation of the
types. Equality of the formal positions characterizes agreement across
all instantiations. Correct object identity still requires routing the
reader to its own keyword. The fixed context alias remains separate.

The CLI passed 512 projections and rejected ten malformed requests.
RBS::DefinitionBuilder agreed on the owner and types for 60 projections
across six children, two readers and five variants. CRuby and RBS::Test
checked 9,470 reads with admitted inputs. Changing the name result from
N to D alone broke type agreement. Copying decl into name alone also
broke identity. Changing both kept the wrong object and restored type
agreement. The synthetic GlobalEntry[Symbol, Symbol] hid the changed
formal position in the concrete types.

RBS's own Class#update calls the constructor with values from supplied
keywords or existing readers. The same type can describe an old field
and its replacement. Trace that choice next, including explicit nil.

## Forty-third review • 2026-12-12

[KeywordUpdate](ENTRY_CONSTRUCTION.md#omitted-keywords-and-explicit-nil)
traces optional keywords through a pure reader default, forwarding and
construction. Checking tagged sources when all keys are supplied and
when all are omitted is necessary and sufficient for correct selection
for every subset. This uses the fact that a local branches only on its
own presence. The CLI matched 1,024 calls and 256 independent exhaustive
comparisons and rejected ten malformed requests.

RBS 4.2.0's AST::Declarations::Class#update matched all 128 subsets of
seven keywords and 896 reader identities. A fixed edit that forwarded
self.location passed the RBS::Test checks and declaration equality but
ignored nil on all 64 calls supplying it. The JSON representations
differed exactly in the location field on those calls. The Ruby adapter
rejected 13 unsupported changes.

The proof assumes a particular constructor and stable readers. A real
caller can still give a correct method the wrong value. Sorter#sort_decl
calls update twice with members on three declaration classes. Check both
the call sites and each implementation next.

## Forty-fourth review • 2026-12-12

[UpdatePair](ENTRY_CONSTRUCTION.md#two-updates-in-rbssorter) composes two
updates to one field. The second result has the last argument and the
other readers keep their original values. Correct delivery at both
calls requires both current locals. Checking only the final object
against the second local can miss an incorrect first argument.

The Lean file for the three RBS 4.2.0 declaration classes is regenerated
from their constructor and update projections. For Class, Module and
Interface, CRuby ran the original Sorter and three fixed mutations.
TracePoint connected both calls in all 12 runs. All 24 arguments and
results passed RBS::Test. Seven unrelated edits were rejected.

For the flat example with methods z and a, a stale first argument alone
left the final order unchanged. Reusing the receiver's previous members
at the second site kept z before a. These are observations of particular
receivers. The proof requires no ordering property or exhaustive list
of runtime classes. It leaves open how the first result affects the
second local. Follow this dependency through a nested declaration next.

## Forty-fifth review • 2026-12-12

[UpdatePair](ENTRY_CONSTRUCTION.md#when-the-next-array-depends-on-the-first-result)
compares first arguments x and y with correctly forwarded second calls.
For a fixed continuation the criterion is equality of the observations
of next(x) and next(y). If the view can distinguish two results, agreement
for every pure continuation is equivalent to x = y. This does not imply
that the real sorter exposes every mismatch.

Eight CRuby runs with Class or Module parents produced 16 declaration
frames and 32 updates. The original and edited versions both returned a
sorted child to the recursive map. The edited first call discarded that
child. Even the correctly forwarded second array held the original one.
RBS::Writer emitted different method orders for initial z,a and identical
bytes for a,z. The test reparsed the signatures and rechecked the order.

The recursive result must reach the visibility pass. Next check whether
the intermediate declaration can be removed by reading the newly built
array directly. Keep allocation and dispatch observable in the experiment.

## Forty-sixth review • 2026-12-12

[Removing an intermediate declaration](ENTRY_CONSTRUCTION.md#removing-an-intermediate-declaration)
preserves final reader values for every pure continuation exactly when
the direct input is the original mapped array in the chosen model.
The proof assumes successful, stable reader and constructor behavior.

CRuby matched RBS and JSON on five flat and nested examples. Declaration
construction counts fell from 14 to 7. Deleting the update without
changing the next read failed both nested controls. With an inherited
update and overridden initializer, the edit changed how many objects
were published and whether the result was the first published object.
An override that rejected the intermediate value also changed an
exception into a successful return.

Of 92 RBS 4.2.0 signature files, 90 yielded identical RBS and JSON with
952 versus 476 target constructions. Both versions raised NoMethodError
on the other two. A three-line alias reproduces that failure in the
unmodified gem. Compare the original bucket initialization against its
append sites next, without combining that change with this refactoring.

## Forty-seventh review • 2026-12-12

[SorterBuckets](SORTER_BUCKETS.md) starts from the original gem. Prism
found 21 append sites with 19 destinations. The required record has 19
fields. The Ruby initializer has 18 arrays and RBS::Test rejected it.
A class alias reached the uninitialized other_decls branch in CRuby.

Lean proves that every classified stream over the listed destinations
succeeds exactly when all destinations have arrays. Adding an array
preserves previously successful streams. Ordered delivery assumes the
fallback bucket is unchanged before emission. The event sequence must
match the actual Ruby branch choices and appended values.

One isolated addition recovered both failing files. All 92 outputs
reparsed with the same alias scopes, names and targets. The other 90
kept byte-identical RBS and JSON. Next compare the static diagnostics
for the initializer and measure their reported source positions.

## Forty-eighth review • 2026-12-12

[Steep 2.1.0 and Scarp 0.1.0](SORTER_BUCKETS.md#what-steep-and-scarp-report)
both reported Ruby::FalseAssertion at the original RBS 4.2.0 initializer
when hints were included. The default threshold hid it. A local variable
declaration yielded Ruby::IncompatibleAssignment at hint level. Passing
or returning the hash directly produced default errors. Adding one
empty array cleared those diagnostics.

Eight runs checked the full original or edited sorter plus a separate
probe against the same record alias. Every run reported the control
that passed an integer. All 22 saved diagnostic ranges matched exact
source text. An emoji distinguished character, byte and UTF-16 columns.
These measurements apply to saved expectations only.

This round measured the checker boundary. It added no theorem about
the tools. The prior bucket proof still takes classified events as
inputs. Next inspect how Ruby routes different alias objects.

## Forty-ninth review • 2026-12-12

[SorterAliases](SORTER_BUCKETS.md#which-alias-reaches-which-branch)
projects the ordered Ruby patterns and the RBS ancestry of four alias
kinds. Lean proves the winning pattern criterion and connects the
classification to append success. A synthetic earlier Members::Base
pattern blocks the assumed method alias branch.

Twelve branch visits in CRuby confirmed that only the declaration
aliases reached the missing array. Two scopes used Tag for different
kinds of declaration and g for both instance and singleton aliases.
After adding the empty array and reparsing, both declaration targets,
four method signatures, owners and alias links were preserved.

This proof assumes the extracted class chain and alias kind are faithful.
It says nothing about effective visibility after sorting. A preliminary
private reader example changed accessibility while keeping the same
type. Examine that case independently next.

## Fiftieth review • 2026-12-12

[Attribute visibility](SORTER_VISIBILITY.md) changed in the unmodified
RBS 4.2.0 sorter. The instance and singleton attribute branches erase
inline visibility after the annotation pass. Their buckets retain no
separate public and private groups. A private singleton method can also
leave a private marker active for an unrelated instance attribute.

The 34 fixtures cover 80 method and alias decisions. All method types
stayed fixed. Twenty-four methods became public and four became private.
CRuby matched the original accessibility. Three standalone private
markers on singleton attributes produced temporary private annotations
even though DefinitionBuilder reported public methods.

Lean characterized when the emitted section markers preserve visibility
and replayed all 34 cases. Next compare retaining the temporary value
with treating a missing singleton modifier as public, and tie the
comparison to the actual edits.

## Fifty-first review • 2026-12-12

[Two isolated edits](SORTER_VISIBILITY.md#comparing-two-local-edits)
replayed the original 34 fixtures. Retaining both temporary attribute
annotations fixed the prior failures but changed eight public singleton
methods to private. Also defaulting singleton attributes without inline
modifiers to public kept all 52 public and 28 private methods. The method
types, defining owners and alias targets matched in both variants.

Lean proves a unique compatible policy among the three binary source
choices when input and output marker sequences are arbitrary. Ruby
matches complete sources to the permitted edits. The generated file
replays 60 attribute observations, and verification rejects mismatched
proof bytes. The proof trusts the mapping from source to policy.

A preliminary replay on the bundled signatures changed 67 successful
outputs at the byte level. A public modifier can be redundant. Check
whether it can safely be omitted in each output context next.

## Fifty-second review • 2026-12-12

[Minimal visibility modifiers](SORTER_VISIBILITY.md#emitting-only-necessary-modifiers)
are determined by the desired access and the default at the output site.
Lean proves the unique choice that preserves access and omits a modifier
whenever possible. The 30 attribute fixtures omitted 18 modifiers and
kept nine private and three public. All 80 access decisions matched.

Among 90 successful bundled files the always-explicit policy changed
67 outputs relative to the original sorter. The conditional policy
changed one. Both kept the three private TypeNameResolver reader
declarations, though public_send can access all three in CRuby.

DefinitionBuilder compared 542 methods from the sorted files and 83
from the two unchanged files that hit the class alias failure. The raw
output comparison exposed missing use directives in three signatures.
Type resolution was compared with those imports restored. Investigate
their omission independently next.

## Fifty-third review • 2026-12-12

[Sorter#run](SORTER_USES.md) dropped three explicit imports in the
bundled RBS 4.2.0 signatures. DefinitionBuilder failed to find two
names. The third, `Comment` in `CommentBlock#initialize`, resolved to
`::RBS::AST::Comment` instead of `::Prism::Comment`. This silent change
survives a check that only asks whether a definition can be built.

The isolated forwarding edit passed all five small controls and restored
the three selected method types in raw sorted output. TracePoint observed
the parser's directive objects entering the writer. Of 92 files, 87 gave
identical output and the two unrelated class alias failures persisted.

Lean showed exactly when a dropped import changes a reference under a
fixed fallback. That assumption needs review for declaration edits.
With a sibling declaration still in scope, deleting `Lib::Gone` left
`use Lib::*` unchanged but switched the result of `Kept#value` from
`::Lib::Gone?` to `::Gone?` in a separate probe. Test the effective
binding and target existence in both environments next.

## Fifty-fourth review • 2026-12-12

[Wildcard imports](SORTER_USES.md#when-the-directives-stay-unchanged)
made the declaration inventory part of name resolution. The same
`use Lib::*` text yielded different bindings before and after deleting
`Lib::Gone`. An explicit alias written after the wildcard overrode it.
When written first it became visible only after the deletion.

Both RBS 4.2.0 and 4.3.0 preserved three of ten edits across fifteen
environments each. The versions differ in how failures appear. Empty
expansion raised KeyError on 4.2.0 and contributed no binding on 4.3.0.
For an explicit import of a deleted type, 4.3.0 still built the original
method type while 4.2.0 raised NoTypeFoundError.

Lean verifies the last applicable binding and requires both build
success and a shared existing target. Both pinned bundles recheck the
observed snapshots and reject a planted success on a deleted target.
The extractor supplies the clause expansion and declaration inventory.
Only the queried path is checked. The next experiment asks which of
these conditions the validation command already enforces.

## Fifty-fifth review • 2026-12-12

[Running rbs validate](SORTER_USES.md#what-validation-detects) in
isolated directories reproduced a distinction between resolving a
method type and checking it. RBS 4.3.0 returned the original type
after its class disappeared under an explicit import. Validation
caught the missing class. Version 4.2.0 also rejected the reference.

Of 16 edits on each version, validation accepted 9 on 4.2.0 and 11
on 4.3.0. Three per version kept the same target and left all explicit
imports intact. The other successes changed the selected declaration,
left a dangling explicit import, or did both. A later alias could
hide a missing earlier target in the final import map.

Lean shows that once both referenced targets exist, comparing the
selected heads suffices for this one reference. Checking all explicit
imports additionally enforces the stronger edit policy. The tests
check the premise independently on each observed snapshot. A counterexample
shows the shortcut fails without it.

The shared refactoring cases now include a shadowed explicit import
and simultaneous failures. The next experiment follows a changed
target into a concrete consumer where the selected class can differ
without changing the method's scalar return.

## Fifty-sixth review • 2026-12-12

[Following a changed receiver](SORTER_USES.md#following-the-result-into-a-client)
showed why the observed consequence depends on the caller. Every
signature validated. Of 18 decisions for `input.value&.size`, Steep
and Scarp agreed with Lean on all of them. Changing the expression
type from `Integer?` to `String?` broke the narrow nullable return.
The union still worked, and the strict return already failed on nil.

Lean also shows how to check all previous result requirements with
one inclusion. The method table and the nullable receiver contract
are inputs. CRuby ran 13 examples with supplied providers. The
subsequent `bit_length` call failed for a string. An Integer result
could remain 7 or change to 11 while satisfying the same contract.

A separate refactoring probe found a deleted type in a method type
parameter bound. The ordinary method-type traversal returned only
`X?`. Check extraction coverage for these references next, separately
from their effects on callers.

## Fifty-seventh review • 2026-12-12

[Type parameter references](TYPE_BOUNDS.md) remained in a declaration
after class deletion even though a call returning nil still worked.
For both relative and absolute names, ordinary method traversal yielded
only `X?`. Visiting method and enclosing class parameters recovered
upper bounds, lower bounds and class defaults. Both RBS versions rejected
method defaults during parsing.

In 24 signatures per version, validation missed the four deleted method
bounds. Steep and Scarp on the 4.2.0 bundle also missed the class lower
bound in both spellings. A deleted class default produced a signature
diagnostic in both tools and a caller-body mismatch only in Scarp.

Lean characterized when an inventory check on a scan suffices for all
required keys. The probe checks direct class names and distinguishes
path coverage from location coverage for edits. The refactoring
experiment uses the same upper-bound case. Next, investigate a name
nested inside a type parameter root.

## Fifty-eighth review • 2026-12-12

[Recursive bound traversal](TYPE_BOUNDS.md#nested-occurrences-in-a-bound)
found all fourteen occurrences of `Lib::Gone` in eight expressions.
Only one was a root name. Both pinned versions returned nil from
`upper_bound` for five shapes, while `upper_bound_type` retained all
eight roots. Four installed core controls distinguished type variables
and literals from named references.

Proc traversal reported the return before self. Lean compared complete
site occurrences up to permutation and rejected both a missing site
and a duplicate that kept the name counts unchanged. Every target
occurrence resolved before deletion and was unresolved afterwards.
The proof assumes the projected tree and the independent span inventory.

Variables need their own binding check. A preliminary probe of
`TypeParam.rename` changed a nested `Array[A]` to `Array[P]` but left
a direct `A` untouched. Investigate class reopening and generated
constructor signatures next.

## Fifty-ninth review • 2026-12-12

[Root variable substitution](TYPE_BOUNDS.md#renaming-a-variable-at-the-root)
exposed two effects of the same stale name in both RBS versions. A class
reopened with fresh names failed in three direct-variable cases. The
generated constructor captured the class parameter in two method
bounds. Both nested shapes, Array and optional, kept the original slot.

The isolated worker applied substitution at the root and preserved all
15 bindings. Both workers rejected an intentionally changed dependency.
The method comparison used in the refactoring experiment already applies
a separate substitution to parameter roots before renaming. Its six
method-bound controls used the unmodified installed gem.

Lean checks a slot and its enclosing constructors under arbitrary
interpretations of the arguments and wrappers. It trusts the Ruby scope
projection. Knowing which variable the generated signature selects
still leaves the question of how callers instantiate its upper bound.
Check explicit applications and diagnostic thresholds next.

## Sixtieth review • 2026-12-12

[Explicit type applications](TYPE_BOUNDS.md#explicit-type-arguments-at-a-constructor-call)
exposed four changed decisions between source and generated contracts
even though both accepted the same number of cases. Lean characterizes
exact arity, membership in the instantiated upper bound and the condition
under which swapping the first two bound slots preserves all decisions.

On 32 calls Steep and Scarp reported no default diagnostics and 28
upper-bound hints. A direct generic method produced the same pattern
as the two generated constructors. The fixed String bound produced
only the four expected hints. Separate controls distinguished short
and long type arguments from a missing value argument.

The Steep trace captured the earlier String arguments, the comparison
against an uninstantiated variable and the subsequent substitution of
untyped for the final parameter. An actual Float argument then passed
the default check in all three variable-bound cases. The fixed bound
caught the Float. Next, vary constructor generation and upper-bound
instantiation independently in isolated workers.

## Sixty-first review • 2026-12-12

[Two independent switches](TYPE_BOUNDS.md#two-independent-stages)
isolated the generated bound and its application in Steep. Changing the
name selected by the bound alone kept 12 differences from the original
contract in 32 applications. Applying the earlier arguments alone matched
the generated type but disagreed with the source on four calls. Changing
both matched every source decision. Lean proves the need for both in
the shadowing example and replays all 144 worker comparisons.

The four Float controls used identical String arguments in all three
slots. Applying the upper bound sufficed to catch all four value errors.
To expose capture we needed calls with different first and second types.
An independent run of the stock Scarp CLI matched the installed worker.

The earlier arguments in this matrix were all valid. When an earlier
argument violates its own bound, Steep can replace it with untyped.
Next compare the declared dependency with the type used during recovery.

## Sixty-second review • 2026-12-12

[Two successive bounds](TYPE_BOUNDS.md#recovery-after-a-failed-first-bound)
showed why the first decision must remain available. The Steep worker
applying earlier arguments let six dependent comparisons proceed through
`untyped`. Three would have failed against the original first argument.
A fixed second bound still supplied an independent decision. Lean
characterizes these cases and checks the combined decision against both
declared constraints. The replay covers 96 actual comparisons.

The provider called `upcase` on its first argument and returned the
second. Both installed checkers accepted this provider and produced
no default diagnostics on the eight original calls. Four failed in
CRuby before returning. A concrete return type after recovery can
therefore accompany a call that fails inside the method. Next compare
which operation is reached when a client uses the return value.

## Sixty-third review • 2026-12-12

[Provider and client failures](TYPE_BOUNDS.md#where-the-call-fails)
separated the type assigned to a call from whether it returned. With
identical signatures, the same Integer receiver and the same exception
operation, four failures moved across the provider boundary. A sentinel
showed whether the assignment completed. Lean replayed all 24 outcomes
and proves exactly when including the site distinguishes two providers.

Both CLIs accepted all three providers and reported ten type argument
hints on the eight clients. The experimental Steep worker inferred an
Integer receiver and flagged one client call. Only the provider returning
directly reached that call for the input in question.

The next real signature is the first overload of Array.try_convert.
Its first upper bound uses the second parameter. Applying only earlier
arguments leaves that dependency unresolved. Compare this overload
alone with the complete core declaration.

## Sixty-fourth review • 2026-12-12

[Array.try_convert](TYPE_BOUNDS.md#a-forward-reference-in-arraytry_convert)
in RBS 4.2.0 uses U in the upper bound of A before declaring U.
Ordinary calls exercised all three overloads. CRuby preserved the
input array or the result of the single call to to_ary. The String
control returned nil. Only the single-candidate control rejected
the box and String arguments.

Explicit type arguments exposed twelve hints in each installed CLI.
The Steep workers using no substitution or earlier arguments retained
Array[U]. Using the complete explicit list recovered four concrete
array results, matching both the core declaration and the isolated
copy. Lean checked 36 recorded comparisons and six concrete examples
and provides a counterexample construction for arbitrary reader domains.

A successful array bound permits reads. The observed object identity
also permits writes to affect the original array. Next check whether
recovery or a wider explicit type can hide an unsafe append.

## Sixty-fifth review • 2026-12-12

[Writing through a shared result](ARRAYS.md#appending-through-the-result-of-arraytry_convert)
combined the forward bound with read and append obligations. Supplying
the later argument in the Steep worker restored diagnostics on the
two narrow explicit string appends. It still allowed the wider write.
RBS::Test accepted the changed array at the wider type and rejected it
at its original type.

The existing array checker supplied an empty string as the witness.
Lean proved the same value breaks every valid original array under
sharing and checked both arrays after each of 12 concrete appends.
CRuby confirmed every conversion returned the original object, while
each explicit copy left the original array intact.

A separate observation from tydy concerns parentheses at the root of
the first explicit type argument. Next test this on the unbounded
Hash.try_convert overload so forward references cannot mask lost
arguments.

## Sixty-sixth review • 2026-12-12

[Reading explicit type arguments](TYPE_BOUNDS.md#reading-an-explicit-type-argument-list)
isolated the location problem found in the parallel tydy investigation.
For Hash.try_convert, grouping the whole first type hid the next argument
in four examples. The return type became Hash[untyped, untyped]. Both
installed CLIs reported an arity hint and missed the method call error.
The other six cases produced a call error. All ten failed in CRuby.

The measured argument lists agree with a prefix scan. Lean proves the
precise separator condition for complete coverage, and changing one
observed flag breaks the replay. The count criterion depends on the
prefix property. An edit that can replace one argument with another
also needs a comparison of the resolved entries.

Next try parsing the complete list in a separate checker process.
Preserve locations in the original source and use nested commas and
non-ASCII text as controls.

## Sixty-seventh review • 2026-12-12

[Reading a tuple and reparsing original slices](TYPE_BOUNDS.md#rechecking-argument-spans-in-the-original-buffer)
restored six missing call errors in an isolated Steep worker. All
fourteen valid upcase controls remained valid. The adapter checked
the original source buffer and rejected a byte offset after an emoji.
Lean proved that projecting each endpoint preserves the selected
characters and replayed 52 ranges.

A trailing comment exposed a limit of wrapping the arguments directly
in brackets. Moving the closing bracket to a new line preserved the
two types and left a comma inside a literal alone. Nine syntax probes
document where the candidate falls back to Steep's installed parser.

This comparison assumes the intended annotation already belongs to the
call being checked. Next trace that association in actual public library
sources and at a call moved by an edit.

## Ownership of explicit type arguments

[Prism and Steep](TYPE_BOUNDS.md#which-call-owns-an-explicit-type-argument-comment)
agreed on receiving selector coordinates for 44 installed comments.
The [Lean model](Rbs/TypeArgumentOwner.lean) follows the first
eligible selector on each subtree and checks the entire owner list.
RBS::Buffer#lines provided an actual annotation and method contract.
The same comment moved from map to keep after joining their lines
and disappeared after a multiline block's closing end. The two
checkers reported the retargeted call even though CRuby preserved
the result. A stale observed owner was rejected in Lean. Four
additional controls showed where the ordinary-selector projection
is insufficient, including the interior of Data.define and
Struct.new arguments. The next iteration investigates those guards.

## Type arguments inside Data and Struct factories

[The factory probe](TYPE_BOUNDS.md#factory-call-arguments-and-explicit-annotations)
separates a send's argument interval from the block passed to it.
Fourteen controls distinguish boundary lines, spellings and safe
navigation. In variants of two installed declarations, the same
explicit String argument was ignored on an interior line but was
read on the line of the closing parenthesis. Steep and Scarp then
reported argument mismatches while CRuby instances kept the same
values and fields. Lean rejected extending the guard across that
last line. Two heredoc controls still disagree with the projection;
the gap also occurs for an ordinary callee.

## Type argument annotations in declaration headers

[The header probe](TYPE_BOUNDS.md#explicit-annotations-around-ruby-declarations)
distinguishes the excluded class and module headers from the one
suppressed line in a method's parameter and singleton receiver scopes.
Reformatting the default Set constructor in RBS::Types::Variable
changed its instantiated type while both checkers stayed quiet.
A minimal helper made the resulting diagnostic difference visible.
CRuby preserved the Set contents and supplied-argument identity.
Lean rejected a stale parameter end line and verified that the
projected factory and header restrictions can be applied in either
order.

## Type argument comments in interpolated heredocs

[The RBS CLI banner probe](TYPE_BOUNDS.md#explicit-annotations-inside-interpolated-strings)
compares six interpolation shapes and three variants of an installed
banner. An unchanged comment attached to join after a heredoc to
quoted string conversion. Both checkers emitted an unexpected type
argument hint while CRuby's banner bytes and default diagnostics
were unchanged. The Lean replay rejects extended projected ranges
that incorrectly allow the heredoc comment to attach. The next
experiment combines the observed owner and ordered arguments.

## Call identity paired with resolved type arguments

[The paired replay](TYPE_BOUNDS.md#comparing-calls-with-their-resolved-type-arguments)
identified changed associations even when comparison of the call set
and the type argument list separately passed. It also detected a
changed alias expansion with the same qualified alias name, label and
comment text. A shared comment was applied to two sibling calls, so
the probe identified the active call from the checker frame.
Both checkers kept default diagnostics unchanged and Ruby results
agreed across the edits. The next experiment needs a correspondence
derived from a real source edit.

## Selector transport during a real source edit

[The Buffer replacement replay](TYPE_BOUNDS.md#transporting-a-call-selector-through-a-replacement)
used the unedited part of a single replacement to locate the same
call across a block reformat. Lean verified the selector's bytes
and the changed or preserved argument pair. A multibyte insertion
shifted the call and introduced a decoy with the same spelling.
The replay rejected the decoy and stopped before comparing an
overwritten selector. CRuby kept the same outputs and range-error
path, and both checkers reported no default diagnostics.

## Factory type argument precedence

[The factory precedence replay](TYPE_BOUNDS.md#outer-annotations-can-change-the-factory-mask)
distinguishes an application at the opener, a terminal assertion
and recursion from a block to its child send. Steep's AST could
retain the outer application while the method checker omitted
its argument vector. Both checkers reported the inner String
and Integer mismatch when they read the inner application.
The wrappers showed that a closing assertion can be consumed by
an outer array and passed through by an assignment or return.

## Array#map specialization under a changed receiver

[The specialization replay](TYPE_BOUNDS.md#an-unchanged-explicit-argument-can-specialize-a-different-block)
kept the same explicit String, selected declaration and result
`Array[String]` in the installed Buffer client. The changed
receiver shifted the instantiated block parameter from
`Range[Integer]` to Integer. Both checkers caught the difference
once the block called `begin`. RBS::Test rejected the altered
dependency signature on all three original buffer inputs.

## Type argument positions across CRLF normalization

[The line endings replay](TYPE_BOUNDS.md#lifting-type-argument-comment-positions-across-crlf)
separates parser character offsets from original character and
UTF-8 byte offsets. Steep lost the annotation in the three CRLF
forms, despite matching diagnostics and Ruby results. Lifting the
range recovered the original comment in the isolated AST.
Lean rejected the stale normalized coordinates.

## Recovered CRLF annotations in the checker

[The checker replay](TYPE_BOUNDS.md#lifting-a-crlf-annotation-through-method-checking)
supplies the lifted metadata to Steep while retaining each
original CRLF buffer. Across four Buffer variants, the attached
calls, applied arguments and diagnostic locations match stock LF.
The replay distinguishes an attached call, a detached comment
and an annotation moved to an outer call.

## Multiple lifted comments and value assertions

[The line inventory replay](TYPE_BOUNDS.md#lifting-multiple-annotations-without-conflating-shared-reads)
restored four comments from one CRLF buffer. One comment fed
two sibling calls, and their independently identified reads
both survived. Another preserved the distinction between the
local read and its asserted array type. A partial lift kept
the diagnostic while losing one explicit argument vector.

## Value assertions in Tydy extraction

[The extraction replay](TYPE_BOUNDS.md#the-value-type-after-extracting-an-asserted-argument)
compares two concrete Tydy outputs. Keeping a type assertion on
the consumer's local read hid the producer's narrower array type.
The later append exposed that change in both checkers. Moving
the assertion with the extracted producer preserved its element
domain, and Lean replayed the shared write distinction.

## Expected types in Tydy local extraction

[The contextual extraction replay](TYPE_BOUNDS.md#expected-types-and-empty-arrays-in-extract-local)
observed a direct empty array lose its contextual String type
when removed from its consumer. The checker also observed an
untyped element on both sides of the nested generic control.
The Lean replay uses the observed producer types and verifies
that the empty runtime array alone cannot distinguish the
projected element domains.

## Explicit type arguments and a nested literal

[The explicit context replay](TYPE_BOUNDS.md#explicit-array-arguments-in-a-nested-identity-call)
tracked an Array argument to the selected id contract and
its nested empty array. Tydy preserved all three original
forms when extracting. Dropping the String annotation changed
the producer type while default diagnostics stayed stable.

## Explicit arguments at different levels of a generic call

[The nested context replay](TYPE_BOUNDS.md#a-nested-generic-call-can-interrupt-contextual-typing)
kept the same selected outer contract with either an untyped
or a String-typed inner literal. Conflicting raw applications
were both read and then produced an outer selection error.
CRuby kept the same empty result.

## String overload identity and a common result

[The indexing replay](TYPE_BOUNDS.md#equal-result-types-can-hide-different-string-indexing-overloads)
identified two distinct String#[] clauses inside the installed
Buffer implementation. The indexing result and enclosing map
result agreed. A mixed argument retained the map result while
Steep failed to select any indexing overload.

## Bracket identity through Tydy extraction

[The extraction replay](TYPE_BOUNDS.md#string-indexing-overloads-across-a-real-extraction)
preserved both bracket tokens and the selected range overload
when Tydy extracted a literal index expression. Changing the
assignment to an Integer preserved the result type and
diagnostics while changing the selected declaration and CRuby
value.

## Receiver and index evaluation order

[The indexing order replay](TYPE_BOUNDS.md#receiver-evaluation-can-affect-an-extracted-index)
verified a Tydy refusal on a preceding receiver call and
accepted extraction on a literal receiver. The forced edit
preserved the selected String range clause and default
diagnostics while reversing the CRuby events and shortening
the substring.

## Early exceptions before an extracted operand

[The exception replay](TYPE_BOUNDS.md#a-failing-predecessor-must-skip-an-extracted-operand)
verified a Tydy `769f555` refusal on a failing receiver call
and accepted extraction on the literal String control. Forcing
the refused extraction kept a clean Scarp check. Scarp types
each indexing call as `::String#[]` with argument
`::Range[::Integer]` and result `(::String | nil)`, the range
clause at line 1417 of the core signature it loaded.
`scarp check --format=json --calls` from the checkout `f0960e1`
and from scarp 0.1.0 in the observation bundle agree on this
fixture, both against the pinned RBS 4.2.0 core. The final
`RuntimeError` stays, while `offset()` runs beforehand and the
CRuby trace changes from `[:receiver]` to
`[:offset, :receiver]`. [IndexException](Rbs/IndexException.lean)
proves preservation under a pure, non-failing predecessor
premise, proves early-exception skipping and trace divergence
for any initial trace, and rejects a forced replay that keeps
the final exception while dropping the preceding `:offset`
event.

## An argument skipped by safe navigation

[The safe-navigation replay](TYPE_BOUNDS.md#a-nil-receiver-must-skip-an-extracted-argument)
verified a Tydy refusal of `key()` in `item&.fetch(key())` and
an accepted extraction of `:tea`. Forcing the refused edit
keeps a nil result when the receiver is nil and records
`[:key]`. A present hash returns `"cup"` with `[:key]` either
way. The symbol returns the same value and no events before and
after the write. Scarp, from the checkout `f0960e1` and from
scarp 0.1.0, types each `fetch` as `::Hash#fetch` with result
`(::String | nil)` and no diagnostics. The clause is
`(::Hash::_Key key) -> V` at line 1180.
[SafeSkip](Rbs/SafeSkip.lean) proves the symbol hoist preserves
every trace, proves a nil receiver skips `key`, and rejects a
replay that keeps nil while dropping `:key`.

## The right operand of && and ||

[The short-circuit replay](TYPE_BOUNDS.md#short-circuit-operands)
verified that Tydy refuses `key()` and `:tea` on the right of
`&&` and of `||`, and writes `:tea` when `item.fetch(:tea)` is
not under either operator. Forcing the effectful hoist keeps
the short-circuit result and records `[:key]`. The evaluating
path returns `"cup"` with `[:key]` either way. Forcing the
pure hoist records no events. Scarp types each `fetch` as
`::Hash#fetch` returning `::String`, the single-key clause at
line 1180, with no diagnostics.
[ShortCircuit](Rbs/ShortCircuit.lean) proves the skip, the
effectful hoist, and preservation of a pure right operand, and
rejects a replay that keeps false and drops `:key`.

## A block that runs once per element

[The block replay](TYPE_BOUNDS.md#a-block-that-runs-once-per-element)
verified that Tydy refuses to inline `key()` into `map` and
writes `item.fetch(:tea)` when the symbol is read once outside
a block. One element records `[:key]` for both the inside and
the outside form and returns `["cup"]`. Two elements return
`["cup", "cup"]`, with `[:key, :key]` inside the block and
`[:key]` outside it. A symbol records no events for either
count. Scarp types `map` as `::Array#map` at the block clause
on line 1288 and each `fetch` as `::Hash#fetch` at line 1180,
with no diagnostics.
[BlockRepeat](Rbs/BlockRepeat.lean) proves one event per run,
agreement at one element, disagreement at two, preservation of
a pure value, and rejects two cups that keep only one `:key`.

## An iteration that uses next

[The next replay](TYPE_BOUNDS.md#an-iteration-that-uses-next)
verified that Tydy keeps `key()` after `next` and writes
`item.fetch(:tea)` when `next` cannot skip the read. A nil
element returns `[""]` with no events when `key()` is after
`next`, and `[""]` with `[:key]` when `key()` is before it.
A present hash returns `["cup"]` with `[:key]` either way.
A symbol records nothing on the skipped iteration and on the
completed one. Scarp types `map` as `::Array#map` at line 1288
and each `fetch` as `::Hash#fetch` at line 1180, with no
diagnostics. The checkout `f0960e1` and scarp 0.1.0 agree.
[NextSkip](Rbs/NextSkip.lean) proves the skipped iteration
does not run the trailing effect, proves the hoist adds that
event, preserves a pure trailing expression, and rejects a
replay that keeps `[""]` and adds `:key`.

## A call inventory for an extract and an inline

[The inventory replay](TYPE_BOUNDS.md#a-call-inventory-for-an-extract-and-an-inline)
ran Tydy's extract of `pick()` from inside `use`, then the
inline that restores the bytes. Both programs make `use` and
`pick`. The comments stay `Symbol` on `use` and `String` on
`pick`. A one-line `use(pick()) # $ String` omits `pick`.
CRuby returns `"tea"` and `[:pick, :use]` for each source.
Scarp types both calls and does not report the explicit
application. The checkout `f0960e1` and scarp 0.1.0 agree.
[TypeArgumentInventory](Rbs/TypeArgumentInventory.lean) proves
the round trip, rejects a pairing that drops `pick`, rejects
the other program's omitted `pick` on this program, and
rejects these links for a program that makes `keep` instead.

## Two pick calls distinguished by a role

[The role replay](TYPE_BOUNDS.md#two-pick-calls-distinguished-by-a-role)
ran Tydy's extract of `pick(:inner)` from the argument of
`pick(:outer)`, then the inline that restores the bytes.
The sites are `outer` and `inner`, not the shared method
name. Both keep `Symbol` on `outer` and `String` on `inner`.
CRuby returns `"inner"` and `[:inner, :outer]` for the
original, the extract, and a copy of `Symbol` onto `inner`.
Scarp types both calls as `::Tray#pick` returning `::Symbol`,
with no diagnostics, and does not report the role or the
explicit application. The checkout `f0960e1` and scarp 0.1.0
agree. [TypeArgumentRole](Rbs/TypeArgumentRole.lean) proves
the role round trip, rejects a pairing that only names
`pick`, and rejects the copied arguments.

## Two pick(:same) calls at different places

[The place replay](TYPE_BOUNDS.md#two-picksame-calls-at-different-places)
ran Tydy's extract of the `pick(:same)` that carries `String`.
The selectors are at offsets 229 and 262. After the extract
they are at 226 and 280. The retained selector's bytes stay
`pick`. The moved selector's old place does not transport.
CRuby returns `"same"` and `[:same, :used, :same]` for the
original, the extract, and the exchanged comments. Scarp
types both calls as `::Tray#pick` returning `::Symbol`, with
no diagnostics, and does not report the place. The checkout
`f0960e1` and scarp 0.1.0 agree.
[TypeArgumentPlace](Rbs/TypeArgumentPlace.lean) proves the
two places, rejects one site for both, and rejects the
exchanged arguments.

## A selector the extract renames

[The spelling replay](TYPE_BOUNDS.md#a-selector-the-extract-renames)
ran Tydy's extract of `pick(:same)`. The use that was `pick`
becomes `saved`. The moved call is still spelled `pick`, and
its comment stays `String`. CRuby returns `"same"` and
`[:same, :used, :same]` on both sides. Scarp types both
remaining `pick` calls as `::Tray#pick` returning `::Symbol`,
with no diagnostics. The checkout `f0960e1` and scarp 0.1.0
agree. [TypeArgumentSpelling](Rbs/TypeArgumentSpelling.lean)
rejects pairing `pick` with `saved` while the type arguments
stay `String`.

## The comment text and Scarp's return type

[The comment replay](TYPE_BOUNDS.md#the-comment-text-and-scarps-return-type)
ran the same extract. The moved call's comment stays `String`.
Scarp reports `::Symbol` for both `pick` calls, with no
diagnostics. CRuby returns `"same"` and `[:same, :used, :same]`
before and after. The checkout `f0960e1` and scarp 0.1.0 agree.
[TypeArgumentComment](Rbs/TypeArgumentComment.lean) rejects
storing `String` as that return type and storing `::Symbol`
as the comment, while the Ruby result stays `"same"`.

## The argument type is the role

[The argument replay](TYPE_BOUNDS.md#the-argument-type-is-the-role)
ran the same extract. Each `pick` has one argument typed
`::Symbol`. The moved call's comment stays `String`, and the
return stays `::Symbol`. CRuby returns `"same"` and
`[:same, :used, :same]` before and after. The checkout
`f0960e1` and scarp 0.1.0 agree.
[TypeArgumentArgument](Rbs/TypeArgumentArgument.lean) rejects
storing `String` as that argument type while the role value
stays `"same"` and the return stays `::Symbol`.

## A comment exchange that cannot move the printed types

[The occurrence replay](TYPE_BOUNDS.md#a-comment-exchange-that-cannot-move-the-printed-types)
compared the original comments, the extract, and the exchanged
comments on `[T] (Symbol, ?Symbol?) -> Symbol`. `T` is absent
from the arguments and the return, so either comment leaves
those types unchanged. Scarp prints `::Symbol` for the argument
and the return on all three, with no diagnostics. CRuby returns
`"same"` and `[:same, :used, :same]` on all three. The checkout
`f0960e1` and scarp 0.1.0 agree.
[TypeArgumentOccurrence](Rbs/TypeArgumentOccurrence.lean) rejects
an inventory that keeps that role value and changes either
printed type.

## A return that follows the comment

[The instantiation replay](TYPE_BOUNDS.md#a-return-that-follows-the-comment)
ran `[T] (Symbol) -> T` with comments `String` and `Symbol`.
The printed returns are `::String` and `::Symbol`. The
argument stays `::Symbol`. Both comments report
`Ruby::MethodBodyTypeMismatch`, because the body has type
`::Symbol` and the method is declared as `T`. CRuby returns
`"same"` and `[:same]` for both. The checkout `f0960e1` and
scarp 0.1.0 agree.
[TypeArgumentInstantiation](Rbs/TypeArgumentInstantiation.lean)
rejects keeping one return for the other while the role
value stays `"same"`.

## The mismatch message is not the call return

[The mismatch replay](TYPE_BOUNDS.md#the-mismatch-message-is-not-the-call-return)
ran the same two comments. Both messages name the body as
`::Symbol` and the declaration as `T`, and neither message
contains `::String`. The `String` call returns `::String`.
The `Symbol` call returns `::Symbol`. CRuby returns `"same"`
and `[:same]` for both. The checkout `f0960e1` and scarp
0.1.0 agree.
[TypeArgumentMismatch](Rbs/TypeArgumentMismatch.lean) rejects
reading the body's `::Symbol` as the `String` call's return
while the role value stays `"same"`.

## The mismatch sits on the method name

[The place replay](TYPE_BOUNDS.md#the-mismatch-sits-on-the-method-name)
ran both comments. Scarp's columns are zero-based and the
end column is exclusive. Line 6, columns 6 to 10, is `pick`
in `def pick`. Line 11, columns 4 to 15, is the call
`pick(:same)`. Both comments report
`Ruby::MethodBodyTypeMismatch` on the definition span. The
`String` call returns `::String` and the `Symbol` call
returns `::Symbol`. CRuby returns `:same` and records
`[:same]` for both. The checkout `f0960e1` and scarp 0.1.0
agree.
[MismatchPlace](Rbs/MismatchPlace.lean) rejects giving the
mismatch the call's range while the role value stays
`"same"`.

## A blank line moves the mismatch

[The shift replay](TYPE_BOUNDS.md#a-blank-line-moves-the-mismatch)
inserts one blank line above `def pick`. The diagnostic
moves from line 6 to line 7. Columns 6 to 10 still name
`pick`. The call moves from line 11 to line 12. `String`
prints `::String` and `Symbol` prints `::Symbol` on both
layouts. CRuby returns `:same` and records `[:same]` for
each. The checkout `f0960e1` and scarp 0.1.0 agree.
[MismatchShift](Rbs/MismatchShift.lean) rejects keeping
line 6 after the insertion while the role value stays
`"same"`.

## A blank line below the method leaves the mismatch

[The gap replay](TYPE_BOUNDS.md#a-blank-line-below-the-method-leaves-the-mismatch)
inserts one blank line after `def pick` and before the
call. The diagnostic stays on line 6, columns 6 to 10.
The call moves from line 11 to line 12. `String` prints
`::String` and `Symbol` prints `::Symbol` with and
without the gap. CRuby returns `:same` and records
`[:same]` for each. The checkout `f0960e1` and scarp
0.1.0 agree.
[MismatchGap](Rbs/MismatchGap.lean) rejects giving the
diagnostic line 7 while the role value stays `"same"`.

## The callback is its own method

[The callback replay](TUPLES.md#the-callback-is-its-own-method)
runs `Marker#call` on `["c", "c"]` before `Basket#publish`
uses it. The returning run and the raising run both leave
`["temporary", "persistent"]`. `publish` restores slot 0
to `["a", "persistent"]`. A nil value does not call the
method. Scarp reports no diagnostics. The checkout
`f0960e1` and scarp 0.1.0 agree.
[CallbackBody](Rbs/CallbackBody.lean) rejects treating the
raising exit as the returning exit.

## The store's length and the guard's length

[The length replay](ARRAYS.md#the-stores-length-and-the-guards-length)
runs `xs[1] = 1` with and without `return 0 if xs.length < 1`.
The guarded empty array stays `[]` and returns 0. The
unguarded empty array becomes `[nil, 1]` and `bit_length`
raises `NoMethodError`. `[2]` becomes `[2, 1]` and returns
2 either way. Scarp reports no diagnostics. The checkout
`f0960e1` and scarp 0.1.0 agree.
[LengthGuard](Rbs/LengthGuard.lean) rejects treating the
empty array as reachable at index 1 when the guard provides
length 1.

## A freezing callback is observed first

[The freeze replay](TUPLES.md#a-freezing-callback-is-observed-first)
runs `Marker#call` on `["c", "c"]` before `Basket#publish`
uses it. The array stays `["c", "c"]` and is frozen. Publish
raises `FrozenError` and leaves that array. The cause is
nil when the body returned, and the supplied `RuntimeError`
when the body raised. Scarp reports no diagnostics. The
checkout `f0960e1` and scarp 0.1.0 agree.
[FrozenCallback](Rbs/FrozenCallback.lean) rejects restoring
slot 0 when that observation says the array is frozen.

## Two constant lookup orders

[The mixin replay](test/constant_location_mixins.rb) runs
both layouts on CRuby 3.4.8. Prepend on the ancestor
makes `const_get` return `:mixin` and
`const_source_location` report the parent's line. Include
on the receiver selects `:mixin` for both.
[ConstantLocation](Rbs/ConstantLocation.lean) rejects
using one owner order for both lookups
(`ancestor_prepend_diverges`, `receiver_include_agrees`).
On that prepend layout, `extract-local` writes nothing and
the blocker names both owners. Receiver-only `include`
stays refused: both lookups select `Mixin`, and the
blocker names that owner twice, because the fragment does
not check the included declaration's line. Scarp checkout
`f0960e1` checked the calls.
