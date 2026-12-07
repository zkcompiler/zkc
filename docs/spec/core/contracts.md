# Core language: agreements, specification-only programs and the declaration

Three kinds of data say how a definition is meant to be used. None changes the
[meaning](meaning.md) of a body.

## Agreements

An agreement is a set of inputs, or of outputs, of one protocol that are copies of
one source value held by several roles: ports of one type with different holders,
each named once. An honest execution starts with equal copies. A statement about a
side that holds one copy refers to that copy.

Admission checks the copies of a body against the agreements of its header
([the check of copies](language.md#the-check-of-copies)): a protocol that passes,
run on inputs whose agreed copies are equal, returns outputs whose agreed copies
are equal.

## Specification-only programs

A function or protocol marked specification-only is part of the package and is
never applied by a deployed definition. Such a program states something about a
protocol, an extractor or a simulator for example, and no role runs it. Tests
execute it, and a statement is made of it as of any other definition.

## The declaration

A declaration selects a protocol of an admitted program and fixes how it is deployed
as a scheme. It is a document of its own, beside the package. It does not change the
program: it gives the scheme its [lines](lines.md).

| Field | Content |
|---|---|
| Key | the declaration's own key |
| Entry | the protocol, by its key |
| Kinds | for each role of the entry, whether it is online (it runs when a proof is made or checked), offline (its messages were published before) or ideal (a service plays it) |
| Construction | how the public coins are obtained: *interactive*, the roles run as they are; *derived*, with a suite, an optional tag of the session and, for a decoder of the suite, the bound on how many times it may be tried for one value; or *authored*, the protocol states its own challenges |
| Prover | the role that proves, where the events of the protocol do not determine it |
| Layout | a module, the sites of the coins that the proof carries, and for each message that the proof omits the definition that recovers it |
| Retry | a bound and the site of the attempt that is retried |
| Samples | the definition that derives the prover's private coins, at each reach of a sampled coin (the most units that its reading takes); none where those coins are the world's |
| Grinds, commitments, pins | the bits of a grind at its sites; the scheme of a commitment for a kind, with the sites of its keys; the hash and the digest of a value pinned at a site |
| Application | bytes of the application, bound into the proof identity |

A suite and a layout are *modules*: for each member, the slot that it fills and the
key of the definition of the program that fills it. A slot with several members (a
leaf at each leaf type, a `squeeze` at each reach of a coin, the decoders) is told apart by
the signatures of the definitions, and a decoder may be bound to a law by the law's
canonical key. The slots of a suite and of a layout are those of
[the telling line](lines.md#the-line-that-tells-the-public-coins) and of
[the transport](lines.md#a-layout-is-its-leaves). Every member is a function of the
admitted program, with no requirement, that cannot stop.

A scheme's context is no field of its declaration: it is inputs of the entry that
both roles hold, after the protocol's own, so the statement holds it and the
transcript absorbs it with the statement.

The declaration is resolved against the admitted program once
([the record](lines.md#the-record)), and a declaration that a check refuses has no
lines. A scheme with a proof has a layout; a derived scheme has a suite; an
interactive scheme has neither, no derivation of its samples and no retry.

A scheme has no output that says whether the verifier accepted. The verifier
accepts by returning: a stop of the verifier is a rejection, whatever its reason,
and a guard is how a body rejects.

The [proof identity](package.md#identities) is computed over the closure of the
entry and the declaration, with every field of the declaration in it: two
declarations that differ in a field have different identities.
