# The units and a deployment

A unit is a component written in code, with its meaning and its law. The [folders of
`QuodLibrary`](development.md#the-library-quodlibrary) hold the units of the library. This page says
what the record of a unit is, what an author chooses of a deployment and what refuses a choice, and
what a unit supplies for the types that it declares.

## The record of a unit and its meaning

The record of a unit is in the folder's `Datum`: what a text names and a deployment uses. The `Unit`
of the folder is that record with its meaning, and with a proof of what is asked of what the unit
supplies (`Demonstrandum.PlacedUnit.Lawful`), which is in no digest. `Catalogue/Datum` lists the
records of the library and `Catalogue` (a module) the units with their meanings, and the records of
the second list are the first list by definition. `Catalogue/Placed` says what the catalogue places
at a use of the line, of the arithmetic and of the group. `Provers` (a module) lists what a prover
runs of the units: what makes the provers of a transport, and the programs that commit and present
of a commitment. This is in no digest of a unit or of an instance: a prover that is made in another
way has another digest itself, and a statement of completeness names it.

`Group`, `Hash` and `MessageHash` are in no catalogue and have no `Unit`. The goal of `Schnorr` is
stated over the first and the last, and `Hash` is used by tests alone.

## The choices of a deployment

What an author chooses of a deployment is data over the records: the profile of the formats, how the
proof is carried, and the uses of units. A line holds the use of its transport. The commitments are
a list of their own. Each holds the kind of messages that it serves and is used under the key of
that kind, so the choices say what each kind is and which commitment serves it, and the class of the
queries of its hash has that key. The units of the protocol are the other list, and a key names one
use of the deployment. The text of a scheme makes these choices, as that of the opened entry does
(`Entry.choices`), and the instance of the scheme is made from that value. Closing the choices at a
list of records and a capacity writes a pin for each use: the digest of what its unit declares there
and the digest of its unit's meaning. What closing refuses is in the text of its module
([`Quod.Codec.Deployment`](../quod/Quod/Codec/Deployment.lean)), and a choice that it takes may be
refused later:

| what closing takes | who refuses it |
| --- | --- |
| the name of a function that nobody knows, the empty name too, and a hash whose reply has more bytes than the function that is named gives | what is published of an instance, which asks that the functions that a deployment names answer every operation that its units declare (`Demonstrandum.HashRule.answerAll`), and who runs the verifier: the native side asks the same of a deployment (`erat/tool/tests/closing.rs`) |
| a capacity below the largest block of coins that the verifier draws | the admission of a scheme; the verifier itself rejects at such a block |
| a slot of fewer bytes than a coin needs, such as 8 for the integers modulo `2 ^ 255 - 19` | the coverage of a goal, and the making of an instance (`Demonstrandum.CheckedScheme.deployed`), each at the numbers of values of a model; there the verifier itself rejects every proof, and the prover gives none |
| units that make no model together, such as two that answer one operation | the meaning of a deployment, which is none, so no statement is published of it |
| a commitment to a kind that its unit does not serve, such as a tree to vectors of `3 * m` entries | the deployment makes no verifier, so a scheme has no instance there and nothing is published of one |
| units that are not those of the scheme | the admission of a scheme; an instance has the verifier too, and its deployment has to make this one |
| commitments to other kinds than the stages of the scheme ask: to one that no stage asks, none to one that a stage asks, or to another kind under its key | the admission of a scheme |

Of its units together closing asks what a valid assembly asks of the units of its library
(`Demonstrandum.Ownership.valid_vocabulary`): what they declare beside the kinds of the commitments
is one vocabulary, none of them declares a kind, no two are declared under one name, and each fits
the others. What a unit is written over is a vocabulary, and it has what the unit declares, in its
order. A unit of the deployment declares each type, function and operation of it in the same words,
and a commitment holds each kind of it. No deployment that has a meaning is refused for this
(`Demonstrandum.Catalogue.together_of_assembly`).
A unit refuses the arguments that it does not take: the transport takes no slots of no bytes, since
every coin would be the same. What the arguments give a unit that takes none, or a number of bytes,
is read in one place (`QuodLibrary.Arguments`): what such a unit declares, what it supplies and what
a prover runs of it are functions of that.

## The types that a unit supplies

A unit that declares a primitive type supplies it (`Demonstrandum.SuppliedType`): the type of Lean
that stands at its key, the equality of its values, their format with its two laws, and their ranks
where coins are drawn from it. A read is to look at no more bytes than its value has, which no law
says: a test reads a long sequence of the values of each type of the catalogue, and fails where that
is slow (`QuodLibraryTests.Catalogue.Reads`). The types of the units of a deployment are together
the carriers of its model, so a unit is given at any carriers that hold its own types at their keys.
Two units that supply one type do not stand together, and the deployment then has no meaning. The
arithmetic of a field takes the modulus and the bytes of an element from its use, and asks only that
there is a residue and that the bytes hold every residue. That the modulus is a prime is a fact
about a number which the deployment names, so a published statement over a field proves it of that
number, or takes it as a premise. The primes that schemes are deployed at are proved to be ones in
`QuodLibrary.Arithmetic.Primes`, and `QuodLibrary.Arithmetic.Primality` decides whether a number is
one at the size of a field. A deployment holds one field at most: the arithmetic declares the same
keys at every use, so closing refuses a second one. A scheme over two fields, such as the scalars of
a curve and its base field, has no deployment with this version of the unit.

The tree of hashes and the flat hash supply the type of a digest that they say, under the key of
their use (`QuodLibrary.Digest`). Its values and its format are the bytes of a digest, so a root and
each sibling of an opening take a byte of a proof for each byte of the digest. The hash answers with
a sequence of bytes, and is asked at such: the code packs a digest where it says one, and unpacks it
where it hears one, by two functions that the unit declares. So a node of the tree is hashed at the
format of two sequences, in which a byte from 128 up takes two (`QuodLibrary.HashTree.nodeHash`). No
coin is drawn of the type, so it has no ranks.

A group stands in a deployment with its scalars, as one unit that supplies both types
(`QuodLibrary.PrimeGroup`): the functions of a unit are given at the types that it supplies itself,
so a group over the scalars of another unit is in no catalogue, as that of `Group`. The unit takes
the modulus, the order and the bytes of an element and of a scalar. It asks that the modulus is
above one, that there is a scalar and that the bytes hold every residue and every scalar. It asks
neither that the modulus or the order is a prime nor that the order divides the modulus less one:
these are facts about the numbers of a deployment, as the prime of a field is. What reads as an
element is of the group, since a read asks that the power by the order is one. The scalars stand
under the key of the field, so a deployment has the arithmetic of a field or this group. A scheme
that computes with one value in both has no deployment with these versions of the two units.
