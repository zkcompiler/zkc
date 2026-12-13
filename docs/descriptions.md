# Descriptions

A [description](../quod/Quod/Description/Description.lean) writes an interaction once
for its formal roles. Its meaning comes from ordinary programs and a separate decision.
Consider the [product sumcheck](../quod/QuodTests/Description/Sumcheck.lean). Each
round carries a private table and a public field element. A child protocol at the end
can use the public point and the prover's remaining witness. The caller declares the
child's inputs, public record and effects while leaving the choice of child open.

## Check at the step

[Joint typing](../quod/Quod/Description/Typing.lean) assigns every value a type and
holders. Start with the public claim and one witness per role. Positions count from the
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
parameter and every key must satisfy the bound.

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
fail a more restrictive classification.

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

## Invoke a child

`Step.invoke` records the child protocol slot, the natural arguments at this use,
the players in child role order, the claim and witnesses, and the expected types.
The [transcript](../quod/Quod/Description/Transcript.lean) includes the child's record as
one entry, even if empty. The [program](../quod/Quod/Description/Program.lean) binds it
from the child's return. The [decision](../quod/Quod/Description/Decision.lean) takes
one entry from its input and passes that entry to the child decision. Both retain it
for the caller.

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

[Request.generate](../quod/Quod/Description/Project.lean) takes `.live roles` or
`.decide`. An empty live group listens to public events without any witnesses.
A decision runs later on a claim and a transcript. A live selection must be in range.
Duplicates and permutations select the same group. Witnesses and private results
stay in the original formal order. To specialize a child, include each child role
whose player belongs to that group.

[Scope.invoke](../quod/Quod/Description/Scope.lean) assigns one slot per static call
after all ordinary slots. It records the protocol, natural operands and ordered players
at the same time. A public branch contributes the sites of all arms in order. A loop
contributes the sites of its body once, including at a zero bound. A private branch
cannot contain a protocol call. Live code appends each player's address to the natural
arguments. The decision needs only the original naturals.

`Step.program_invoke` and `Step.decision_invoke` characterize the public bindings
and the added site of a successful call. `Request.generate_header` relates the generated
slots to the list of child requests. [Tests](../quod/QuodTests/Description/Projection.lean)
also compare the actual instructions under branches and loops with the expected sites.

## Link a protocol root

Use `store.linkDescription vocabulary entry` to [resolve](../quod/Quod/Store/Link.lean)
one instance and inspect the reached names. Each protocol slot must be filled by
a linked description in program mode. The same [table](../quod/Quod/Store/Table.lean)
handles ordinary definitions, packages and descriptions. Every reachable name must
have a unique occurrence. Even a slot unused by all requested groups must fit.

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
- `Store.programs_iff` and `Store.programsFor_iff` identify the checked instance
  and require exact, checked emissions at every position. An arbitrary well-typed
  source still goes through the requested code checks.

Names in these results are relative to the supplied store. Authentication of bytes,
a persistent cache and a tag for a complete deployment are separate questions. See
[linking ordinary code](composing-code.md#linking-a-stored-entry) for the scope of
the existing verifier tag.
