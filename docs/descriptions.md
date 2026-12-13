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
