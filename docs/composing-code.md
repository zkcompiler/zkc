# Composing checked code

One example ties the contracts together. A loop reads a cell whose type depends on the
round. A helper takes the round number as a parameter. A sender calls the loop and sends
its result. One caller uses the same sender at two lengths. Another installs a package
that handles a send locally and uses the loop to update its state.

The [example and its proofs](../demonstrandum/DemonstrandumTests/Semantics/Function.lean)
show that extracting the helper preserves the process for every interpretation, including
failed calls. At lengths one and two a particular reader produces two different bits.
At the same length twice the sender still sends twice.

## Supplying a primitive

A primitive can inspect its declared naturals and the types of its declared families.
For a family of arity zero it can ask only for the type at `[]`. If the family came from a
loop, an extra argument could otherwise displace the current index. The written code
could then agree at every legal use and still change behavior after helper extraction.

Use [`FunctionMeaning`](../demonstrandum/Demonstrandum/Semantics/Spec/Function.lean).
Its input is `DeclaredStatics`. Read a family with its position, its arguments and a proof
of their count. Use `inputs.values` for the representation expected by type evaluation.

| A primitive's domain | How to supply its meaning |
|---|---|
| Can construct a result at every instance with typed arguments | `.total` with the result function |
| May decline a call by its declaration | `.guarded` with the proof of the guard and an option-valued function |
| Unguarded and some raw instances have an empty result type | `run` with the proof `defined` that it answers whenever the result type has a value |

The vocabulary check requires `FunctionDecl.canReturn`. An unguarded declaration can rely
on the classes of its parameters and on the values it takes. For example, a function can
pair a supplied index below `n` with a Boolean even if `n` could be zero. A function that
takes no values cannot promise that index at arbitrary `n`. The
[structural check](../quod/Quod/Datum/Ty/Facts.lean) recognizes a sequence of literal
length zero even at an empty item type, including inside another sequence. Its item must
still be in scope. The check does not assume that an input sequence has a first element
or that a variant chose a particular case.

For checked calls the [domain law](../demonstrandum/Demonstrandum/Semantics/Checked/Function.lean)
supplies the result condition from typed inputs. The call does not traverse the result type
to decide that condition. Checking admission of a ground operation can still inspect its
types. The [existence theorem](../demonstrandum/Demonstrandum/Semantics/Signature.lean)
gives an interpretation over inhabited carriers and supplied formats. It makes no claim
about the computation, format laws or security of a particular implementation.

## Replacing a filler

Use [`Environment.Agree`](../demonstrandum/Demonstrandum/Semantics/Checked/Congruence.lean)
to compare fillings of a checked definition or package. Families must agree at the
arities of the header, and slots and packages must have the same meanings. When the
families stay in place, `Environment.Agree.of_fillings` reduces this to ordered pairs of
fillers and their leading size arguments. Apply `meaning_congr` or
`packageMeaning_congr`. Check the interfaces of both instances independently.

Equality of processes preserves the operation nodes and exits. Local work needs its own
argument. The [cost bound](../demonstrandum/Demonstrandum/Semantics/Spends.lean)
on operations does not reconstruct attempts to evaluate pure primitives.

## Linking a stored entry

Call `store.link vocabulary entry` in program mode. Its checked result gives both
`result.code` and `result.tag naturals`. Use `store.resolve vocabulary entry` for an optional
definition alone, or `scheme.tag store vocabulary` for an optional verifier tag. Pass
`statement := true` only to link code for a statement. A statement itself uses code in hand
and imports no store.

- A reachable name must have exactly one occurrence. Unrelated components and storage
  order have no effect on success, code or diagnostics.
- Every edge keeps its position and leading arguments. A shared child is checked once
  during linking. Each occurrence still has its own call. A cycle, a protocol edge on a
  definition or package, a wrong kind or a binding that does not fit prevents linking.
- [`Store.resolve_eq_some_iff`](../quod/Quod/Store/Link.lean) characterizes success by a
  checked vocabulary, [finite bindings](../quod/Quod/Store/Binding.lean) to the actual open
  items and recursive code checks. A [raw walk](../quod/Quod/Store/Graph.lean) alone
  can traverse a cycle. It succeeds exactly when each reached name occurs once.
  `Store.walk_error` locates a reachable missing or duplicate name on failure.
- Given `h : store.walk entry = .ok walk`, `(Store.coverage h).agrees` justifies using
  `Store.mk walk.finished` in place of the original store. Its `below` lemma gives the
  same agreement at every reachable child. See
  [linking from the completed items](../quod/QuodTests/Store/Order.lean).

For a [protocol root](descriptions.md#link-a-protocol-root), use `store.linkDescription`
or select a batch with `store.programs`. A protocol edge must designate a linked
description. A verifier tag still requires a linked ordinary definition.

The [verifier tag](../quod/Quod/Store/Tag.lean) hashes the ordered first visits and the
supplied naturals with the same framing as before. It does not check the number of entry
arguments, the calling convention, the prover, keys or goals.

Each [digest](../quod/Quod/Bytes/Digest.lean) occupies exactly 32 bytes. The tag input
determines both lists uniquely. For two successful links in one vocabulary,
`Resolution.eq_or_conflict_of_tag_eq` says that an equal tag gives the same entry,
naturals and resolution unless different tag inputs have equal digests or a shared
name denotes different items across stores. The [same-store
proof](../quod/QuodTests/Store/Order.lean) excludes the latter case within a single store.
Two [raw stores](../quod/QuodTests/Store/Resolution.lean) can disagree that way.
Trust in those names requires canonical bytes and recomputing each digest at ingestion.
The comparison makes no assumption about collision resistance.

## Reading a decision

A message label determines its types. A `QueryPosition` adds proof of admission to the
index at the use. The [reader laws](../demonstrandum/Demonstrandum/Semantics/Kind.lean)
relate a written call under the caller's binders to the read at a ground label. Each
kind supplies explicit static arguments to an unguarded function. Its parameter and
result types after substitution must agree with the payload, index and answer. For
example, a block at parameters `(row, n, T)` can use the core sequence reader at
`(n + 1, T)`. The row is still part of the label checked at each query.

At a given view, prove `ReadsFrom sent process` by following the actual answers of the
store. Each requested name must have a message of its label at that position. The
[decision theorem](../demonstrandum/Demonstrandum/Bridge/Program/Decision.lean) compares a run
against this store to the ideal interaction with the same ordered messages. Both may
append further messages and the ideal table may use arbitrary salts. The result covers
adaptive queries, rejection and missing verdicts. The comparison alone assumes a view
and a table.

For a [selected public decision](../demonstrandum/Demonstrandum/Bridge/Program/PublicDecision.lean),
`Execution.run_selected` derives the restriction to queries and shows that the run
preserves both the table and the service state. With the matching live verifier of a
checked description and a successful positioned hearing, `selectedDecision_issued` derives
`ReadsFrom` for the returned view. Every handle used in a query was issued after the initial prefix,
even when an earlier message has the same type. The [worked example](../demonstrandum/DemonstrandumTests/Bridge/Program/PublicDecision.lean)
uses programs retrieved from a checked store.

More generally, [`Model.runs_no_fault`](../demonstrandum/Demonstrandum/Bridge/World/Safety.lean)
rules out a fault in the support of any checked entry that reads the world's table rightly
(`Execution.readsRightly`), run with the right number of static arguments, well-typed
inputs without handles and the interface coverage checked by `Execution.covers`. Checked
code may hold a package that makes handles of its kind from names, and then a name that it
asks the table at need not have been issued. The entry reads the table rightly where it
makes no handle (`Resolved.makesNoHandle`), so every name that it asks at was issued, or where
the operations of its interface hold no query of a kind, so it asks the table at no name,
whatever handles it makes. The programs of a checked description make no handle. This leaves
rejection and stopping possible.
Every successful return also reads at the declared result type.
[Selected goals](selected-goals.md) supply the other hypotheses of the theorem
for the entries the game runs, including a proof returned by the prover; that the
generated code reads the table rightly is decided on the code.

For an actual output value, `idealInteraction_accepts_value_iff` needs no prior
access proof. At a fixed view and table the query-only computation returns the value
exactly when the ideal interaction accepts it. Either result implies `ReadsFrom`.
An arbitrary process can also write, so this comparison requires the read-only
restriction. The [tests](../demonstrandum/DemonstrandumTests/Statement/Store.lean)
include a successful sender that cannot serve as an ideal decision.

[An absent name](../demonstrandum/DemonstrandumTests/Bridge/Program/Named.lean) illustrates why
access matters for the other verdicts. The ideal lookup rejects every output at that
position. The code runner faults, even if the continuation would ignore the answer.
The fault is a missing verdict. The game of soundness counts it for no one, and a game
that reads non-rejection counts it for the adversary.

## Comparing role deployments

A deployment fixes which roles run together and in which order the sides answer.
[Comparing a link with the program of its union](descriptions.md#compare-separate-and-joint-runs)
requires a schedule, a law for each allowed exchange of requests and a choice of exit labels.
A local stop can precede a rejection when the roles run apart. Agreement on acceptance
then leaves a difference in non-rejection. A game that reads non-rejection counts a missing
verdict for the adversary, while the game of soundness reads acceptance.
For [coupled runs](../demonstrandum/Demonstrandum/Bridge/Program/Verdict.lean) that preserve the
other winning conditions and acceptance, charge the probability of a missing verdict
against a rejection on eligible trials. For zero loss it suffices to supply a verdict
on those trials where the reference rejects. Neither run has to decide on all trials.
A proof using the bound must still relate the players, budgets, observations and
distributions of the two games.

In the [broadcast example](../demonstrandum/DemonstrandumTests/Bridge/Program/Verdict.lean)
all programs and the decision come from one checked description. The two judges use
different slots. One stops on a false bit and the other rejects it. Changing the order
of the sides changes the verdict even with a stateless handler. The difference in
non-rejection probability can be one. Exchanging the two local calls in the description
keeps every single-role program, the signature and the decision identical. The two
combined programs give different verdicts on the same input. The theorem `noRecovery`
rules out reconstructing the combined verdict from just that information.
