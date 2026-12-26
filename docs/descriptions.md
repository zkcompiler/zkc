# Descriptions

A [description](../quod/Quod/Description/Description.lean) writes an interaction once
for its formal roles. Its meaning comes from ordinary programs and a separate decision.
Consider the [product sumcheck](../quod/QuodTests/Description/Sumcheck.lean). Each
round carries a private table and a public field element. A child protocol at the end
can use the public point and the prover's remaining witness. The caller declares the
child's inputs, public record and effects while leaving the choice of child open.

## Check at the step

[Joint typing](../quod/Quod/Description/Typing.lean) assigns every value a type and
holders, and returns the [layout](../quod/Quod/Description/Layout.lean): the description with
what typing learned at each step. Every consumer of a description reads the layout, through
the [view](../quod/Quod/Description/Local.lean) of one group of roles, and walks no step
again. Start with the public claim and one witness per role. Positions count from the
most recent binding, starting at zero. A private action reads what its actor holds.
A shared computation reads public values and has no effects. A told check is deferred
to the decision and takes public arguments. Even private copies at every named role do
not give a value to the decision or to the observer with no roles.

Check each role against its own record before combining permissions. An ordinary slot
can only use the local effects of the role that calls it. Each public send, private
handover and coin draw has a step of its own. A private handover requires two distinct
formal roles and the sender must list the receiver. Assigning two child roles to the
same player is legal. Their internal handover stays within that player.

A private branch can involve only its participants. Every arm must return the declared
types to the declared holders. In a public loop, sequence items retain the holders of
their sequences. Check the initializer, next state and round transcript under the
appropriate round indices, even when the round count is zero. A call checks each
formal witness and result in order after substituting the call's natural arguments.
The player's record must cover the corresponding child role, including any private
destinations outside that player.

Use the naturals and slots of the source. Generated role addresses and child programs
are unavailable as source operands. A description with direct package slots is refused.
A role can still call a definition that installs its own package.

`Description.check` runs this judgment first and retains independent [code checks](../quod/Quod/Description/Check.lean)
on each role, the combined public verifiers and the decision. Checking all possible groups
in isolation would miss a self-send erased in every program. The [regressions](../quod/QuodTests/Description/Check.lean)
also show how two other senders can mask an absent permission for one observer at a time.

## Interpret an interface

A [parameter use](../quod/Quod/Datum/Def.lean) specifies which end of a binding to read.
`.direct i` contributes its supplied keys. `.hear i` contributes the corresponding
receives, determined by the same keys. The instance must supply one binding per
parameter. Every key must satisfy the bound and be declared in the vocabulary of the use.

| Bound | Permitted binding |
|---|---|
| `queries` | Only queries of oracle message kinds |
| `localOnly` | Local operations, including queries, with no public or private communication |
| `sent` | Public sends of values or oracle messages |
| `any` | Unrestricted keys |

A role's `says` includes fixed announcements and `.sends i` for a parameter bounded by
`sent`. Only those send parameters support `.hear`. Coins are explicit announcements.
Only a fixed announcement can authorize a concrete send in the source. The parameter
covers a send left open by a child. A role's local work and the decision cannot use
an unrestricted parameter. Overstating a record is allowed and can make a protocol
fail a more restrictive classification. Each operation that a record or the interface
of the decision lists is declared, whether or not a step performs it. So is each that a
slot lists, or the signature of a protocol that the description calls. The refusal names
the operation, or its kind, and the place that lists it: `signature`, `slot` or
`called description`.

For the sumcheck example, the last sender can supply the send of an oracle message.
The verifier then hears the handle of that kind. The decision may query the kind.
[Specialization tests](../quod/QuodTests/Description/Typing.lean) cover both a
query-only prover and a prover that can sample locally.

## Effects of execution

`Description.publicCoin` classifies the declared interfaces separately. There must be a
designated verifier. The designated roles together only hear values or draw coins, and
the decision only queries. A general decision may also perform local work.

The [execution laws](../demonstrandum/Demonstrandum/Semantics/Checked/Description.lean)
apply to checked instances of the generated definitions and typed inputs.
`decision_local` excludes communication from the decision of a jointly typed source.
For public-coin records, `publicVerifier_safe` and `publicDecision_safe` restrict every
performed operation to the corresponding class. These statements permit exits. They
impose no sampling law, message authenticity or security guarantee.

Starting from a successful selection, `ResolvedDescription.program_origin` identifies
the generated definition of the returned code and supplies its ordinary check.
`ResolvedDescription.typed_of_checked` recovers the joint judgment from the checked
root. The [client examples](../demonstrandum/DemonstrandumTests/Semantics/Checked/Description.lean)
apply all three laws using one batch and the runtime input conditions.

## Invoke a child

`Step.invoke` records the child protocol slot, the natural arguments at this use,
the players in child role order, the claim and witnesses, and the expected types.
The transcript of a [view](../quod/Quod/Description/Local.lean) includes the child's record
as one entry, even if empty. The [live code](../quod/Quod/Description/Code.lean) binds it
from the child's return. The decision's code takes one entry from its input and passes that
entry to the child decision. Both retain it for the caller.

With `n` child roles the joint positions just after the invocation are as follows.

| Position | Value | Who can use it |
|---|---|---|
| `0` through `n-1` | Private results, last formal role nearest | The player of that role |
| `n` | Child output | Everyone |
| `n+1` | Child transcript | Everyone |
| `n+2` onward | Earlier bindings | Their original holders |

When migrating the old protocol step `Step.call`, reindex references to older bindings,
including block results and operands inside nested scopes. Leave references to the
child output and private results unchanged. In [this example](../quod/QuodTests/Description/Calls.lean),
the previous position 2 now denotes the message. The old copy of the claim is at 3.
Both versions check, but [their decisions can disagree](../demonstrandum/DemonstrandumTests/Semantics/Checked/Description.lean).
A stored representation would need to distinguish these conventions. Ordinary calls
to definition slots use the same layout as before.

## Select a program

[Request.generate](../quod/Quod/Description/Project.lean) takes `.live roles` or `.decide`.
It refuses a description that does not type. An empty live group listens
to public events without any witnesses. A decision runs later on a claim and a transcript.
The [hearer](../quod/Quod/Description/Hearer.lean) has no generator of its own: it is a call of
the live program of the group of the public verifiers, at the claim and no witness, of which it
gives the transcript. So the public verifiers hear what the other roles say, draw their coins,
compute in public, branch, loop and call as every group does. A description has a hearer where
its public verifiers only hear: the test refuses a step of the verifier's own, a value that
the verifier says or sends in private, a branch of the verifier's roles alone, and a call where
the verifier does not play exactly the child's verifier. The
[demand of coins](../quod/Quod/Description/Demand.lean)
is a fold of the view of the same group: how many coins of which type it draws in each maximal
run of coins, where a heard value closes a run and a call continues the open one. A live selection must be in range.
Duplicates and permutations select the same group. Witnesses and private results
stay in the original formal order. To specialize a child, include each child role
whose player belongs to that group.

The [scope of code](../quod/Quod/Description/Code.lean) assigns one slot per static call
after all ordinary slots. It records the protocol, natural operands and ordered players
at the same time. A public branch contributes the sites of all arms in order. A loop
contributes the sites of its body once, including at a zero bound. A private branch
cannot contain a protocol call. Live code appends each player's address to the natural
arguments. The decision needs only the original naturals.

`Local.program_invoke` and `Local.decision_invoke` characterize the public bindings
and the added site of a successful call. `Request.generate_header` relates the generated
slots to the list of child requests. [Tests](../quod/QuodTests/Description/Projection.lean)
also compare the actual instructions under branches and loops with the expected sites.

## The program of a role

`ResolvedDescription.roleProgram?` gives the generated program
[restricted](../quod/Quod/Description/Role.lean) to what its body reaches. At every level it keeps
the slots and the packages that the code uses, with their fillers, and each header declares what the
item mentions and nothing else. The hearer, the decision and the speaking group's program of a
scheme are of this form. The verifier and the prover are these within the wrappers of the
deployment, whose own headers may declare more than they mention.

So the program of a role depends on what that role runs. A slot that the prover alone calls, and a
function, an operation or a type that only the prover's private code mentions, stand in the
description and in the program of the prover. The program of the verifier has none of them, and an
edit of them leaves its bytes and its digest as they are. A
[test](../schemes/QuodSchemesTests/Support/PrivateCode.lean) holds each of the five schemes to this,
with its deployment.

The wrappers of a commitment take their header from the scheme's vocabulary
([`wrapperVocabulary`](../library/QuodLibrary/Transport/Opening/Wrapper.lean)). It declares what the
deployment and the kinds of the scheme ask for, and what the code under it mentions, such as the
types of the claim. A wrapper that is checked code with the whole vocabulary in its header is
checked code with this one
([`committedVerifier_checked`](../library/QuodLibrary/Transport/Opening/Header.lean)).

Three edits reach what a user pins though the prover's private code alone asks for them:

- **A kind.** A deployment serves each kind that the header of the protocol declares, whoever uses
  it, so the verifier is another.
- **A natural.** The verifier takes every natural of the protocol, so it is another too.
- **A unit.** Where private code needs a unit that the deployment does not use, the deployment gets
  a use of the unit and its pin. The verifier is the same program, and the
  [instance](../quod/Quod/Datum/Instance.lean), which has the deployment, is another.

A generated program is checked in a vocabulary, and the restricted one means the same at every
interpretation of that vocabulary
([`meaning_restrict`](../demonstrandum/Demonstrandum/Bridge/Program/Restrict.lean)).

## Link a protocol root

Use `store.linkDescription vocabulary entry` to [resolve](../quod/Quod/Store/Link.lean)
one instance and inspect the reached names. Each protocol slot must be filled by
a linked description in program mode. The same [table](../quod/Quod/Store/Table.lean)
handles ordinary definitions, packages and descriptions. Every reachable name must
have a unique occurrence. Even a slot unused by all requested groups must fit.
A statement-mode link that encounters a protocol instance reports
`LinkError.protocolInStatement` at that instance.

For each edge, instantiate families and interface parameters, then apply its leading
natural arguments to the child. Check the [contract](../quod/Quod/Description/Linked.lean)
of the resulting instance. The claim, transcript, output, number of remaining naturals,
role order, verifier marks and types of witnesses and results must match. The decision
and each role may use fewer effects than allowed. An implementation with the right
contract can still behave differently. The [binding relation](../quod/Quod/Store/Binding.lean)
identifies the actual implementation at every edge.

Import [Quod.Store.Programs](../quod/Quod/Store/Programs.lean) to ask for several
programs at once. For a protocol of two roles, the following selects both sides,
an observer and the decision.

```lean
store.programs vocabulary entry [.live [0], .live [1], .live [], .decide]
```

The result has one program per request, in request order. A bad request or a failed
check gives `none` for the batch. Even an empty request list requires a valid root.
Use `store.programsFor` when the choice depends on the description itself. This also
returns the resolved instance, so the consumer can use the same source for installation.

For a store entry, start with one of these batch operations. The reference function
`ResolvedDescription.program?` checks only the ordinary code of that projection.
For example, [a self-send](../quod/QuodTests/Store/Programs.lean) disappears in
every projection. All projected definitions check, yet the source is invalid.
The store refuses even an empty batch for that root.

Within one batch, the cache uses the instance name and the canonical request. Each
hit reuses checked code with the same bindings. The caller supplies the leading
arguments of each occurrence. Each execution still performs its own effects.
[Examples](../quod/QuodTests/Store/Programs.lean) use one child at lengths 2 and 3,
swap its players and then give both roles to one player. Sharing code does not bound
the size of a nested transcript type or the number of calls in a run.

- `Store.resolveDescription_iff` characterizes resolution by a checked vocabulary,
  exact finite bindings and the recursive check. `Store.Describes.checked_unique`
  gives uniqueness for a fixed store, vocabulary and root.
- `Store.programsFor_eq` proves that the cache and the local checks return exactly
  what uncached projection and recursive ordinary checks return, including failures.
- `Store.programs_agree` and `Store.programsFor_agree` show that changes outside
  the rooted component preserve the entire batch, including failures.
- `Store.programs_iff` and `Store.programsFor_iff` identify the checked instance
  and require exact, checked emissions at every position. Use `Store.Reads.atPosition`
  on that proof to obtain the corresponding program without inspecting the cache.
  The [joint run example](../demonstrandum/DemonstrandumTests/Semantics/JointRun.lean)
  extracts three programs from a single batch.

Names in these results are relative to the supplied store. Authentication of bytes,
a persistent cache and a tag for a complete deployment are separate questions. See
[linking ordinary code](composing-code.md#linking-a-stored-entry) for the scope of
the existing verifier tag.

## Install the two sides

Use `store.programsFor vocabulary entry Description.sides`. The requests depend on
the verifier marks of the resolved source. The three results, in order, are the
live program of the other roles, the live program of the designated verifiers
together, and the decision. The choice of groups does not require the protocol
to satisfy `publicCoin`. A deployment that relies on that condition must check it.

A live program takes a claim followed by one witness per selected role. A wrapper
whose code is independent of the number of roles can use
[`Resolved.packWitnesses`](../quod/Quod/Description/Packing.lean). Check the adapter
as ordinary code. Its two arguments are always the claim and a tuple, including for
zero or one witness. Its result is the original triple of transcript, public output
and tuple of private results. For a checked adapter, given the right counts of
naturals and witnesses, [`meaning_packWitnesses`](../demonstrandum/Demonstrandum/Semantics/Packing.lean)
proves equality of the two processes. This includes effects and exits. It makes no
statement about the cost of packing.

The [example installation](../quod/QuodTests/Support/Deployment.lean) checks the
public-coin condition and uses the same two definitions throughout. It assigns
addresses in formal order and supplies one unit witness per verifier. Each side
absorbs the framed tag, claim and messages before asking for a draw. The verifier
checks for unread bytes before running the decision. A suffix must cause rejection
even when the decision would stop. The package handles ordinary messages and coins.
A verifier that needs a non-unit input and a terminal that sends an oracle message
can both link but require other providers.

The [execution tests](../demonstrandum/DemonstrandumTests/Semantics/Packing.lean)
cover one and two active verifiers. They vary each draw independently, inspect the
bytes passed to the hash operation and exercise the empty complementary group.
A loop uses the same child twice per round with different verifier roles. Each
occurrence must produce a fresh draw and the decision must check every reply.
A second protocol gives the tag, claim and message the same byte type. Check
each preimage against independently framed bytes, including lengths 127 and 128.
Omitting the claim on both sides would preserve their agreement and still give
the wrong preimage. A test handler supplies fixed replies. The caller supplies
the tag. A deployment must still specify the domain, authentication, formats
and law of its operations.

## Compare separate and joint runs

[`JointRun`](../demonstrandum/Demonstrandum/Semantics/JointRun.lean) fixes the
interpretation, checked instance, two disjoint groups, their three checked programs,
ordinary naturals, distinct addresses, claim and witness vector. The first group asks
the second in `link`. The joint program runs in the order of the description.
On corresponding successes, `JointRun.Common` requires one transcript, one public
output and one vector indexed by formal roles. Each result keeps just the private
entries for its group, in formal order.

A [schedule](../demonstrandum/Demonstrandum/Semantics/Schedule.lean) relates the
actual processes. It relates returns by the chosen condition, matches each operation
at every reply and records exchanges of independent requests. Every allowed exchange
must preserve the two answers in their original positions in the handler monad.
With state this includes the final state. Choose the label for exits explicitly.
The identity distinguishes all exits. A constant forgets which exit occurred.
The handler's effects up to the exit remain observable in both cases.

Given this evidence, `JointRun.compare` allows any two continuations that agree on
the corresponding results. `compare_public` lets either side supply the public
record to the same continuation, which can run the decision. The decision can still
stop or reject. Checking the root alone supplies neither a schedule nor a guarantee
that the decision will reproduce a result.

- In the [bit transfer](../demonstrandum/DemonstrandumTests/Semantics/JointRun.lean),
  the listener asks first. Both programs and the union return the message as their
  public output. The decision on that transcript also returns the message.
  A second example hands a bit to another role in private, reverses the players
  and then gives both roles to the same player. All three calls retain their
  own empty transcripts. Two results of the same player can carry different bits.
- In [two calls of one child](../demonstrandum/DemonstrandumTests/Semantics/Schedule.lean),
  exchanging requests can change who gets which bit even when the final state agrees.
- In the [role-order example](../demonstrandum/DemonstrandumTests/Semantics/RoleOrder.lean),
  one side stops before another rejects. No permission to exchange operations can
  give a schedule with identical exit labels. See [comparing role deployments](composing-code.md).
