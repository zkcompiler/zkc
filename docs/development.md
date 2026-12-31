# Development

## Prerequisites

- [elan](https://github.com/leanprover/elan), which installs the Lean toolchain that
  `lean-toolchain` names.
- [just](https://github.com/casey/just), which runs the commands below.
- [rustup](https://rustup.rs), for the native part alone, which installs the Rust toolchain
  that `erat/rust-toolchain.toml` names.
- Python 3.11 or newer and git for the checks. The layer check uses `tomllib` from the
  Python standard library.

## Layout

| Path | Content |
|---|---|
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the one Lake package of the repository: its libraries, its two requirements (mathlib and the probability library VCVio, at pinned revisions) and the toolchain |
| `quod/` | the source folder of the library `Quod` and of its tests (`QuodTests`); they import nothing of the requirements |
| `demonstrandum/` | the source folder of the library `Demonstrandum`, which imports `Quod` and the requirements, and of its tests (`DemonstrandumTests`) |
| `library/` | versioned units (`QuodLibrary`) and their tests (`QuodLibraryTests`) |
| `schemes/` | schemes, their statements and proofs (`QuodSchemes`) and their tests (`QuodSchemesTests`) |
| `releases/` | [what is released](releases.md): for each text with released schemes their published theorems, the bytes behind the digests of these, and proofs as examples, written from Lean |
| `erat/` | [the native side](native-side.md), a Cargo workspace: what reads code in hand from its canonical bytes and runs it, and the cases that Lean writes for its tests |
| `docs/` | the [index](README.md), this guide, descriptions, checked code, selected goals, the bytes of a proof and the list of holes |
| `scripts/` | the document checker, the Lean source check, the check of holes, the check of layers, the check of digests, the check of the rules for the bytes of a proof, the list of modules, the check of the index of the native cases, the check that the native tests find a mistake, with the mistakes, and the check that known faults are refused, with their list |
| `.github/` | the contribution guide, the pull request template and CI |

A directory is added with its first content, and this table with it.

A library takes every module under its root in its source folder, so the path of a module is
the path of its file under that folder: `quod/Quod/Bytes/Frame.lean` is `Quod.Bytes.Frame`.
Every file is a module of Lean's module system, and the text at its head says what it holds:
`just modules` prints every module with the first line of that text, by folder. The tables below
name the folders. Lake writes its outputs to `.lake/` at the root of the repository, which git
ignores.

A module imports publicly (`public import`) what its statements name, and privately (`import`)
what only its proofs use: a change of a module then rebuilds the proofs of the modules that
import it privately and not what stands on them. This is the rule of a library's modules; a
test module is imported by tests alone. The meaning of code and the statements reach the
requirements through two modules that define nothing (`Demonstrandum.Substrate`,
`Demonstrandum.Probability`), which are imported publicly wherever they are used; the games
and the theory also import the modules of the probability library that they name.

The body of a definition is published (`@[expose]`) where a statement, a later module or a
test computes with it: the modules that a statement of a goal reads, the interpreter and the
cost publish every body. A module of laws publishes the bodies that a later proof unfolds
and no other; a proof is never published.

### The library `Quod`

The folders of `Quod`, each importing only the ones above it:

| Folder | Content |
|---|---|
| `Bytes` | the bytes of a natural, the frame of canonical bytes, the digest, and the same bytes and digest as the kernel computes them, each a natural and proved equal; they know nothing of a datum |
| `Datum` | the data that a statement is read against (keys, written types, vocabularies, definitions, code in hand, goals), the records of a unit, a deployment and an instance, functions on it and the lemmas about those functions that the formal library reads, and under `Check` the checks of a vocabulary and of code; it imports no bytes |
| `Description` | the description of an interaction, what it gives for each role, its check, and the fold of what its public verifiers hear and draw; and a scheme, as a text says it |
| `Codec` | the canonical bytes of the data, each with its reader, built from the pieces of the frame; the digest of code in hand over its parts, with the digest of a node from those of its children; the closing of a deployment, and the digest of an instance |
| `Frontend` | the readings of [a text](language.md): its tokens, its tree, the units that it uses, the kinds of oracle message, the types, the code, the descriptions, the relations and the schemes that it declares, and the places and rules at which a text is refused |
| `Printer` | data as Lean source: the terms, their lines, and a module of declarations in which a name stands for the value above it; it knows no text |
| `Cli` | [the data of a text](language.md#the-data-of-a-text): what the module beside a text declares; under `Rules` [the modules of its rules](language.md#the-rules-of-a-text); and the writer of both |

### The library `Demonstrandum`

The folders of `Demonstrandum`:

| Folder | Content |
|---|---|
| `Substrate`, `Probability` (modules) | the requirements that the meaning of code and the statements read; they define nothing |
| `Game` (a module, and its laws in the folder) | a game; it knows a key and nothing else of code |
| `Semantics/Spec` | the meaning of code: the definitions that a statement is read against; and in `Turns` the rounds of a loop and of a search as compiled code goes through them, which no statement reads |
| `Semantics` beside `Spec` | what is proved about the meaning, with the law of checked code under `Checked`, that code means the same at a larger vocabulary (`Over`), that a part of code is a function on values without lengths (`Unsized`), and the log of a run |
| `Text` | [what a text says](language.md#what-a-text-says): its definitions, its relations and what each side of its protocols does as functions, by recursion on the tree that the parser makes, and the statement that code means the same |
| `Statement` | the worlds, the model, the games of the properties over a scheme's code, what a deployment makes of the programs of a scheme, the statement of a goal at a deployment, and a catalogue of units with their meanings and the primitive types that they supply, which gives the choices of an author their vocabulary, their model and their verifier, with the list beside it of what makes provers; and `Published`, what is published of a scheme at the digest of an instance, and the verdict of an instance |
| `Theory` | the theory of interactions, over games and with no code: a module directly under it holds definitions, and the folder of the same name holds what is proved about them |
| `Bridge` | what joins code to the theory, in folders by what is joined: `World` (one operation through a model's world), `Program` (a program read as a hearing, a speaking or a decision), `Table` (the game at one random function), `Line` (the line's reader and speaker), `Opening` (the game at a table of the line's hash and the hashes of the commitments, and the two handlers that check and commit) and `Goal` (from a route to the statement of a goal) |
| `Source` | the hearing and the acceptance of a description on its source, and the interaction that they give, read as the composition of the theory, the bounds of the hearing, each a fold of the description, and under `Round` the round of a description of one round, read off it, with the theorem that its code is that round; the schemes and the tests import it |
| `Source/Law` | the laws by which a description is read as one joint meaning over the values of all its roles: the whole of each step over one scope (`Whole`), that the steps of a group and of the reader follow it (`Follows`), that the interaction of an export is inside it (`Inside`), what is owed at one claim (`Owes`), the soundness of a whole from the relation after it (`Sound`), and what an author uses of a round (`Round`) |
| `Source/Unsized` | the same laws for values without their lengths, on which [the rules of a text](language.md#the-rules-of-a-text) rest: what a step gives where a description runs (`Site`, `Computed`), a round as typed code (`Round`), evidence of a protocol at relations of typed values (`Relations`), and what the roles that speak pass (`Speaking`) |
| `Publication` (a module, and a folder of the same name) | from the statement of a goal to what is published of an instance, for a scheme with no setup and a goal whose error names no advantage of a solver; and, in the folder, from the games of a goal to that it is published as it is written (`Goal`; what that says is `Statement/Published/Goal`), and from the run of a game to the verdict of an instance (`Verdict`), with what the units of a deployment supply (`Services`), that each of them is installed in what the deployment means (`Installed`), and that a verifier which the deployment carries runs alone and asks what the model answers (`Carried`); the schemes, their tests and those of `Demonstrandum` import them |

The modules under `Semantics` do not import `Demonstrandum.Probability`, and no module under
`Theory` imports one under `Semantics`, `Statement` or `Bridge`. The table of what each folder
imports is in `scripts/check_layers.py`, which `just check-layers` runs: a module that is added
takes the layer of its folder, and an import that the table does not have is refused. A module that a
statement reads may import a law for a proof alone, privately, where the script lists it.
`Statement/Published` is a layer of its own: it names programs by digest, so it imports the
canonical bytes, which the rest of `Statement` does not. A scheme imports it, and a bridge does
not. `Publication` is a layer above the two: it imports the bridges and what is published, and
neither imports it. The tests of a unit reach neither of the two, not through other tests either.
`QuodSchemes.Record` is a layer of its own: what holds of the scheme of every record imports the
units, the bridges and what is published, and no scheme; a scheme imports it.
`Source/Law` and `Source/Unsized` are a layer above the rest of `Source`: their proofs import what
the formal library does, the laws of the meaning too, which a module of `Source` reaches through a
bridge alone. The schemes and the tests import them, and no other module of `Source` does.
`Text` is a layer too: of the frontend it imports the parser and nothing that comes after it, and no
library imports it. The tests put the code that the frontend gives beside it. What a text says of
the instance of its record (`QuodSchemesTests.Support.InstanceAsSaid`) needs both `Text` and
`QuodSchemes.Record`, so it has a layer of its own, with the test that uses it at each published
scheme (`QuodSchemesTests.Record.Said`), and no other test imports it. The command from a
text to its theorems (`QuodSchemesTests.Support.Path`, with `QuodSchemesTests.Support.Bound` for the
bound of a goal in numbers) has a layer of its own too. It imports the frontend, which of the tests
of the schemes the texts alone import besides it, and the published theorems of every scheme, which
no text imports. It reaches nothing of `Text`, and nothing imports it but the commands that count
the lines under these theorems (`QuodSchemesTests.Support.CountLines`) and the lines to read for
them (`QuodSchemesTests.Support.CountLinesToRead`), which are of the same layer.

An interaction of a description is composed from those of its parts by the rules under
`Source/Follows`: the steps of the public verifiers and the steps of the decision follow an
interaction of the theory together, one step after another, through a call of a linked child and
through a loop at any count of rounds. What is kept of what has been heard (`Source/Kept`) goes
along with them and answers the queries of the decision, so a step asks only messages heard by
then, and what a child owes is asked at the claims that it is called with. A decision that asks
oracle messages is read at the table of the payloads heard, where the interaction is the theory's
ideal one (`Source/Follows/Ideal`); what a step adds to that table is in
`Source/Follows/Messages`. A decision that asks none is read at answers fixed beforehand, where
nothing is kept (`Source/Follows/Fixed`). An export is owed of the parts: a call and the rounds of
a child take it from the part that the child's steps follow (`Source/Follows/Parts`).

A bound of what the public verifiers hear or draw is a fold of the description, at the naturals of
a run and with no program (`Description/Tally` of `Quod`): a tally keeps something of each value
heard and each coin drawn, or refuses it. One theorem (`Source/Tally/Tells`) carries what a tally
says to the hearing of the hearer that projection gives. The blocks are such a tally
(`Description/Blocks` of `Quod`), and so are the values heard and their types
(`Source/Tally/Counts`), and the demand of coins that admission and coverage read
(`Description/Demand` of `Quod`), which bounds the coins of a block.
`Source/Tally/Bounds` states the bound that each gives of a checked stage. At given sizes a tally is
computed; at a symbolic count of rounds the author states its value in closed form and proves it
from what one round does to it. A checked description whose public verifiers only hear has the
value of every tally that refuses nothing (`Source/Tally/Total`), so the fold of one is none only of
a tally that refuses something. A bound that is not here is a tally with the rules of the theorem,
not a proof about one description. What the kind of an oracle message says is not among them: how
many answers the decision asks and what each costs speak of a commitment, and stay with the scheme.

A description of one round has its round read off it (`Source/Round`). Its steps are a value heard,
a committed message, a challenge given, a row of challenges, a computation of everyone and a told
check, its decision asks nothing but queries of the kinds that it commits to, and no loop of its
public verifiers reads a sequence. The last of these refuses more than it must: a description whose
verifiers read a copy of their own of an earlier row, or of a sequence that the prover said, is
outside the class, and the tests hold one of each whose code is its round
(`DemonstrandumTests/Source/Round/Rows`). The class is a test of the datum (`Round.isRound`, and
`Round.isPlain` where the round commits to no message). The wire, the hearing and the decision are
folds over the view of no role, so an author writes none of them. That the code of a description is
this round is one statement (`Round.Code`), and it is proved of every description of the class at
every size, by induction over the steps (`Round.Code.of_round`, in `Source/Round/Steps`). Over the
round an author says what each computation and each told check gives where it stands, and gives a
condition before each message, before each block of challenges and at the end, with an error for
each block (`Round.Argument`). The rounds of a row draw their challenges apart. So where each has a
condition on its own challenges, all of them hold together with at most the product of the bounds of
each (`Round.prEvent_drawRow_le`). The library gives the record of the round, the export of the code
and what the code of a caller asks of it. The hearer and the decision that are generated from a
description, of any number of rounds, are inside the interaction of its export
(`Exported.programs_inside`, in `Source/Round/Programs`), so a record over a description is one over
its two programs, which is what the goal of a scheme over the line takes.

The speaking roles of a round are read off their view of the description in the same way
(`Source/Round/Prover`). They are the roles outside the public verifiers, and the class is a test of
the datum (`Round.isSpoken`): they say values that they hold, commit to messages, are given the
challenges, one or a row of them at a time, compute and sample, and nothing else. This refuses more
than it must too: a prover that reads its witness round by round through a row is outside, and the
tests hold one whose run passes its round (`DemonstrandumTests/Source/Round/Rows`). An author says
that the round completes (`Round.Completes`), with the computations of the description computed
where they stand: at every value of each sample and of each challenge, each call gives a value,
each message committed is a payload of its kind, each told check holds with its queries answered by
the payloads committed before it, and a relation that the author chooses holds of the output claim
and the results. How what the roles say is written as messages is a value too, the dual of how a
round is read (`Round.Writing`, in `Source/Round/Writing`). One induction over the steps proves of
every such round, at every size and at every writing of its wire, that the run of the speaking roles
then passes the round at every tape and at the addresses that a caller gives, and returns the output
claim and the result of each role by its value (`Round.Prover.of_round`, in `Source/Round/Spoken`).

What each use takes of a prover follows from it. Over universal values these are the bound on the
generated prover that completeness over the line takes (`Round.Prover.accepts`) and the bound that
the rule of a call takes (`Round.Prover.called`), both of a round that commits to nothing, with rows
of challenges or without. At names over chunks, where a committed message is its payload in the
clear, it is what completeness over a commitment takes (`Round.Prover.sent`, in
`Source/Round/Sent`), of a round whose labels the deployment serves and whose values its formats
read back. The rules of a call and of a loop (`Source/Speaks`) are of a run over universal values
and with no tape. So a round that samples or commits has its prover at a deployment and not in a
loop.

The goals of a scheme are stated at a deployment, a value that makes the verifier and the prover of
the programs of the scheme (`Demonstrandum.Deployment`). The unit of the line gives such values: its
wrappers at a purpose, which is the root of the line, a format and a slot, with commitments or
without. The module that holds a unit's wrapper and the deployments that it makes, named `Wrapper`,
has a layer of its own: it imports what a statement does and no writer of canonical bytes. A
scheme's statement imports it, and what the unit declares, its `Spec`, does not. So a statement over
the line reaches the line's wrapper, and nothing of the codec, the laws, the theory or the bridges.

### The library `QuodLibrary`

| Folder | Content |
|---|---|
| `Arithmetic` | the unit of a field, in the catalogue at a modulus and the bytes of an element, and a field presented for a deployment: its elements ranked, their format in a fixed number of bytes and its two laws, and the integers modulo a number, with the inverses of those that have one |
| `Group` | the unit of a group over the field, with the problem of the discrete logarithm |
| `Hash` | the unit of a random oracle on a claim and a commitment of field elements |
| `MessageHash` | the unit of a random oracle on a group element and a message |
| `PrimeGroup` | the unit of a group of residues with its scalars, in the catalogue at a modulus, an order and the bytes of an element and of a scalar: the residues whose power by the order is one, the group that they are over the integers modulo the order, and their format and its two laws |
| `Transport` | the unit of the line: the wrapper and the sender of a proof in chunks, their laws, what the line makes of the program that speaks (`Proving`), what the verifier and the prover that it makes take and give (`Types`), and the goals of a scheme deployed over the line; under `Opening` the two wrappers of a deployment whose kinds have commitments and their laws; the deployments over the line that a goal is stated at (`Wrapper`), and that a catalogue makes them of the choices of an author (`Chosen`); and that whatever a deployment over the line means is a table of the line's hash and the hashes of its other units (`Installed`) |
| `Commitment` | the code that a commitment gives, the packages that check and that keep the commitments of a deployment, and their laws; the sides of the labels, each with its rules, bound, test and honest prover, put together over the hashes of a table and along a map of labels; the labels that a use serves |
| `Digest` | the type of a digest that a hash of the library says: its declarations under the key of a use, its values and its format, which are the bytes of the digest, and the laws of the two functions between a digest that is said and the bytes that a hash replies |
| `HashTree` | the unit of the binary hash tree as a commitment: its code, the laws of its three programs against the theory's tree, and, at the labels that a use serves, the side of the theory's rules with its test, its bound and its honest prover |
| `Flat` | a hash of the whole payload as a commitment: its code, its unit at a use with the hash as a random function, what its three programs give under fixed functions, and, at the labels that a use serves, the side of the theory's flat hash with its test, its bound and its honest prover |
| `Clear` | the payload in the clear as a commitment |

The record of a unit is in the folder's `Datum`: what a text names and a deployment uses. The `Unit`
of the folder is that record with its meaning, and with a proof of what is asked of what the unit
supplies (`Demonstrandum.PlacedUnit.Lawful`), which is in no digest. `Catalogue/Datum` lists the
records of the library and `Catalogue` (a module) the units with their meanings, and the records of
the second list are the first list by definition. `Catalogue/Placed` says what the catalogue places
at a use of the line, of the arithmetic and of the group. `Provers` (a module) lists what a prover
runs of the units: what makes the provers of a transport, and the programs that commit and present
of a commitment. This is in no digest of a unit or of an instance: a prover that is made in another
way has another digest itself, and a statement of completeness names it.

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

The digest of a meaning is a literal in the record, and no theorem ties it to the meaning: the
command `#meanings_recorded` in `QuodLibraryTests.Axioms` compares the two, and where a meaning
changes it says the new digest. It is SHA-256 of the term of the meaning with every declaration that
the meaning is stated over of `QuodLibrary` and `QuodSchemes`, of their tests and of the tests of
`Demonstrandum`, each numeral, string and name in full, and each declaration with what it is and its
universe parameters in order. What a meaning names of `Quod`, of `Demonstrandum` and of the
libraries that the digest of a [hole's statement](holes.md#what-a-hole-means-for-a-theorem) covers
by name is in it by name alone. A declaration of any other library is refused, and so is a
definition whose body the audit does not see, since its module keeps the body to itself and the
audit does not open the module (`import all`). A version counts from the first release that names
the unit and is [given out](releases.md): from then on a change that gives the unit another meaning
takes another version of the unit. A change before that, and one that says the same in other words,
takes the new digest in the record under the same version, and moves the digests of the instances
that use the unit. No release is given out, and each unit is at version 1.

The number of the language (`Quod.Datum.languageVersion`), which every instance has, stands for the
declarations of `Quod` and of `Demonstrandum` that give code its meaning, a published statement its
content and an instance its verdict (`Quod.Datum.Instance.verdict`). Those that the meaning of a
unit in the library's catalogue goes through are among them, such as the name under which a class of
its queries is counted. So are those that a verdict goes through and no statement does, since the
game of a statement asks a random function and lets the player choose the tag: the tag of a run, the
bytes at which an operation asks a hash, and the value that the bytes of a reply are. What the
number does not hold is that a program outside Lean does the same: the cases of the
[native side](native-side.md) compare the two. The command `#language_recorded` in
`QuodSchemesTests.Axioms` reports the number with a digest of them.

Where a change of one gives a program or a statement another meaning, or an instance another
verdict, the number takes the next value, and the digests of all instances move. Where it says the
same in other words, only the digest in the audit moves. The number counts from the first release
that is given out, as the version of a unit does: until then a change does not move it where every
published statement says of its instance at least what it said. No command tells the cases apart:
whoever moves the digest says in the pull request which it is. The index of the
[cases of the native side](#tests-of-the-native-side) holds the digest too, so `just cases` writes
them again.

Each unit has a `Datum` for declarations and versioned references, and a `Spec`
for the interpretation that a statement may use. Auxiliary proofs live outside
these modules. Arithmetic supplies a coin type and the operations of a field.
Its folder `Spec` holds what a deployment needs of the field besides: one object (`Presented`)
gives the ranks, from which a coin of the field is reduced from bytes, and the formats, and another
one (`Inverses`) computes the inverses.
Hash supplies a random oracle port on a typed claim and commitment. Its
fragment refers to the field without taking ownership of it. Group supplies a
group over the field, written additively, with a generator, and the problem of the discrete
logarithm. MessageHash
supplies a random oracle port on a group element and a message. HashTree supplies the hash of a
leaf and of a node as one random function at two ports, beside the line's hash in one model,
each with a class of its own. Separate ports
can share an instance, and each request, including a hit, uses the class of
that instance.

### The library `QuodSchemes`

| Folder | Content |
|---|---|
| `Schnorr` | the Schnorr signature over a group of prime order: no model covers its goal |
| `OpenedEntry` | an entry of a committed vector opened, deployed over the line with a hash tree as the commitment of its kind |
| `EqualLogarithm` | the equality of two logarithms in a group of residues, deployed over the line: its text and its data, whose record passes what is decided of a scheme over the line, the author's part of its two goals, and what is published of it at the group of its text |
| `SumCheck` | sum-check of a table that both sides have, and two protocols whose layers are checked by it: a tree of products, and a circuit of gates, by the value of its outputs at a point or by its outputs. The four schemes are deployed over the line: one text, its data and its rules, the author's part of the goals (`Author`), and what is published of each at every size and at the digest of one instance (`Released`) |

`Record` is of no one scheme: what holds of the scheme of every record that a text gives. The module
`Record` makes an instance and a prover of a record at a catalogue and what makes provers beside it,
and says what making them has checked: the record has one protocol (`stage_of_made`), whose
programs the two are made of (`programs_of_made`), and its relation is one of what the protocol
claims (`relation_of_made`).
`Record.Instance` says that the protocol is in the class of the sources and takes the given naturals
(`supported_of_made`, `protocol_of_made`), and what the two are where the proof goes over the line,
whatever the record
commits to. A statement can be about the instance (`runsAt_of_made`), and its verifier is the one
that the games run (`verifier_of_made`). The model runs the prover (`runsProver_of_made`), which is
the one that the games run where it takes a witness of the relation (`prover_of_made`). Where the
witness is data, the relation is typed as the games read it (`typed_of_made`). What a published
statement asks of the instance and the scheme together is had once the relation computes the
published one (`publishes_of_made`).
`Record.OverLine.Choices` defines the numbers of a record over the line that a program reads and a
published statement names: the bytes of a slot, the class of the queries and the number of the
blocks of coins. `Record.Placed` says when the choices of a scheme are over the line alone and what
they make at a catalogue, and `Record.OverLine` gives what is published of such a record from that,
the form of its goal and the argument of its author. Where the one protocol of the record is a plain
round, `Record.Round` gives that argument from the author's part of the round, which is one
statement for soundness (`RoundSound`) and one for completeness (`RoundComplete`). The hearer, the
decision and the program that speaks are those that the instance is made of
(`Quod.Datum.Scheme.protocol_of_made`), so the author says nothing of a program. The author states
the part at the units that the uses of the text place, and it holds at whatever the catalogue means
by the choices (`Argues.of_placed`, `Honest.of_placed`), so the author says nothing of an assembly.
Where the protocol has another shape, `Record.Law` gives the argument from evidence of the protocol
(`Argues.of_stage_placed`) and from what its speaking roles owe (`Honest.of_stage_placed`). Of a
record over the line and the arithmetic of one field, `Record.OverLine.Soundness` and
`Record.OverLine.Completeness` have the units once for all, and publish the goals from such evidence
at typed values. Whether the error of a goal covers the protocol is decided at given sizes
(`Record.OverLine.Covers`).
These modules import no scheme.

Start with [selected goals](selected-goals.md), which reads the two goals of `OpenedEntry`.
The layer check requires each proof to reach the approved statement and
refuses a dependency on the other proof through any number of imports.
It checks each scheme specification, including files below `Spec`, against
the list of approved statements and the modules they are allowed to read.
Both proofs still depend on the shared scheme datum and the generated programs, which include the
prover.

In `Schnorr`, the text `schnorr.quod` says the generation of a key, the signing of a
message, the relation and the extraction of the secret, and `Datum` is the module of its data.
`Spec` states the goal of unforgeability with its reduction to the discrete logarithm, and fixes the
checked scheme and the assembly. The template of unforgeability prepares the goal's game, but the
reduction names a generic part that the registry does not have, so no model covers the goal and its
statement is false; the tests show each of the three.

Of the schemes over the line `OpenedEntry` has its programs in Lean. `Generated` defines the hearer,
the decision and the program of the roles that speak as what projection gives of the text's protocol
(`stagePrograms`), and over them the verifier and the prover, the wrappers of the line around the
three (`verifierCode`, `proverCode`). `Code` says what the hearer and the decision mean, and
`Speaker` what the prover's program does. `Spec` writes the deployment over the line that the goals
are stated at (`overLine`). That it makes this verifier and this prover, at the types that the games
write by, is `programs`, which follows in `Instance` from the record of the text
(`Quod.Datum.Scheme.prover_of_made`).

It writes no program out. What a program means is proved in one of two ways. A law of
descriptions says it of every description, at every number of rounds: the program of a group of
roles is the run of the group (`ResolvedDescription.roleProgram_run`), the hearer is the hearing of
the description (`hearing_code`) and the decision, read as deciding, is its decision fold
(`roleDecision_code`). Or `cbv` computes the program that projection gives, and its meaning at a
claim is computed from there. That needs a fixed number of steps, and it gives the values that a
proof goes on with.

In `EqualLogarithm`, the text `equal_logarithm.quod` says the scheme, and `Datum` is the module of
its data. No program and no deployment is written in Lean. `Instance` names the instance and the
prover that the record of the text makes at the library's catalogue (`deployed`). `Argument` is the
author's part, at every group that the unit takes: the relation that the code of the text's relation
computes (`Multiple`, `computes`), the conditions of the round along the wire with the error of one
coin (`argument`), and that the run at a witness passes (`completes`). They are the two statements
that the round of a record asks of its author (`sound_round`, `complete_round`). `Published` has
what is so of the numbers of the text: the unit of the group takes them (`takes`), so the uses place
the line and the group (`placed`), the order is a prime
(`QuodLibrary.Arithmetic.Primes.below256_prime`), and an element of the group is not its zero
(`other_ne`). The kernel decides the checks of the record there (`ready`, `proves`), and the module
states the soundness and the completeness of the instance at its digest, with no premise (`sound`,
`complete`), each by the theorems of a record over the line, and says that these are the goals of
the text as they are written (`sound_goal`, `complete_goal`). The bound of soundness is the one of
the text: the lines that a player hashes and one more, times the share of a scalar in a slot of 64
bytes, `(2 ^ 256 + 1) / 2 ^ 256` over the order. No theorem asks that the modulus is a prime, nor
how many elements the group has. The tests pin the digests of the two programs, decide what the
record fails at other naturals and at a catalogue without its units, and compare the text with its
data.

In `OpenedEntry`, the text `opened_entry.quod` says the scheme, and `Datum` is the module of its
data. The claim of its protocol is a Boolean. Its hearer hears one oracle message, a vector of four
naturals, and draws one block of three coins, two positions below the length and a natural below
`2 ^ 128`. Its decision computes the position asked as the sum of the two positions by the core's
functions, asks the vector there and accepts where the answer is the natural drawn, or the claim is
true and the answer is zero. The relation is that the claim is true and every entry of the vector is
zero. The error of soundness is one in `2 ^ 128` at the lines asked and four more, times the ratio
of the bias of a block of three slots of 32 bytes, and the loss of the tree's hash over digests of
32 bytes, and that of completeness is zero.
The scheme is deployed over the line with the library's hash tree as the commitment of the vector,
whose kind the text declares and the commitment of the deployment holds. `Spec` fixes the checked
scheme, the deployment that its goals are stated at, whose purpose and numbers are those that the
text chooses (`chosen`), the library of the transport unit and the unit of the tree at the key of
the kind, the assembly of two services, the line's hash and the tree's hash,
and the statement over the assembly's registry. `Protocol` gives
the decision of code as one query of the vector at the sum of the positions, by the core's sum of
positions and its equality of data. `Relation` gives the relation's meaning: a true claim with a
vector exactly where every entry is zero, and a false claim with none. In `Generated` the verifier
and the prover are the wrappers of the line with the tree around the scheme's programs. `Code` has
the hearer and the
decision from the laws of descriptions, and the kinds of the hearer fixed by place; `Speaker` says
that the round completes, and gives what the speaking group's program does at names. `Evidence`
gives the hearing of the ideal interaction at names in closed form, the decision's acceptance there
exactly where the answer at the sum is the natural drawn or the claim is true and the answer is
zero, the record of soundness at one block with the error one in the size, whatever the positions
drawn, and the route from the ideal game at tagged claims with its error. `Installation` proves the
installation of the assembly at a table of the two services, the admission and the coverage of the
goals. `Tree` gives the side of every label of code, the library's tree at the labels that the use
serves beside the labels with no commitment: the rules of the commitment at the types of the code,
with the bound of its game, its test and its honest prover; the test and the prover's two programs
are the code of the use. `Stage` gives the conditions that the laws of the two wrappers ask of the
scheme.

`Soundness` proves the goal from the four routes of a deployment, and its statement at the
scheme's assembly, with the error of the deployed route at most the goal's at every budget.
`Knowledge` states straight-line knowledge at the ideal game of the commitment, where the player
says each payload beside its commitment and no hash is asked: the extractor reads the vector of
the commitment heard first; the record of knowledge has the error of a block, three in four and
one in `2 ^ 130`, the chance over the block's three coins that a vector zero at
all positions but one passes with a true claim, which bounds the rest of the block from each coin;
and the state-restoration game of knowledge is bounded by the cells asked and one at that error,
and at the scheme's table at that error times the ratio of the bias of a block of three slots.
Knowledge at the game over wire messages is not stated, and the template of straight-line
knowledge of the model is not instantiated: its extractor is code that performs no operation,
called on the proof, which holds the root and one opening and not the leaves. `Speaker` has the
author's part of the prover: what the check means behind its handle, and that the round completes at
a related claim, with the witness as the payload that the group commits. The speaking group is the
prover of the round by the library's theorem on its class (`Round.Prover.of_round`), so the program
that projection gives of it ends the hearing at names where the ideal decision accepts, and nothing
of that program or of its run is written by hand. `Prover` proves the goal of completeness, with the
error zero, and its statement at the scheme's assembly, from the statement of the library that the
verifier in hand accepts every proof that the prover in hand writes, every premise of which the
modules before it give; a slot of 32 bytes gives every coin of the block.

The tests show the player that commits zeros accepted with a false claim with exactly one in the
size, the position asked computed from both coins (at positions one and two, the entry at three),
the player that commits zero, zero, zero and five with a true claim attaining the error of
knowledge of a block exactly, the vector of zeros in the relation, the error of the evidence of
soundness at the scheme's table below the bound of knowledge there, a related claim accepted by
the ideal interaction at its witness, a vector with an entry zero that the relation of some entry
zero would admit and that the ideal decision refuses, that the goal's error cannot leave out the
loss of the tree's hash, the honest proof of the generated prover accepted by the generated
verifier at fixed functions, the honest run from full caches an acceptance with certainty, and two
other speaking groups: one that commits another vector than its witness, at which that run is a
refusal, and one that gives the second position for the first in its transcript, at which the
premise of the speaking group fails.

`QuodSchemesTests/OpenedEntry/Completeness` states completeness of the ideal interaction by itself,
and the goal does not read it: at a related claim, a witness that is the vector of zeros with a true
claim, the ideal decision accepts at every two positions and natural drawn, where the payload
committed answers each entry of the witness, and it gives the empty tuple; the payload of a witness
is the witness itself.

`Instance` closes the deployment that the text chooses at the library's catalogue, with the tree as
the commitment to the kind of the entries, and says that the record of the text makes the instance
and its prover (`made`). It shows that the model there is that of the scheme's assembly, and that
what the catalogue makes of the choices is the deployment that the goals are stated at. The two
programs are then the ones that the games run, and what a published statement asks of the instance
and the scheme together is had from the record (`Record.Instance`). `Published` states the soundness
and the completeness of the instance, each from the goal, and both at its digest with no premise
(`sound_opening`, `complete_opening`), and says that these are the goals of the text as they are
written. The tests show the deployments that close and give the scheme another verifier or none, as
with a flat hash in the place of the tree; that the verifier in such a deployment has no published
statement at any bound; and that the published soundness is stated over nothing that only a prover
runs. The kernel decides that the verifier of the digest accepts the bytes of a proof, and that it
rejects them with one bit turned.

### The lines under a published theorem

`just count-lines` prints a table with a row for each theorem that publishes a goal of a scheme: how
many lines of `QuodSchemes` it rests on, beside those of the text. The theorems are the ones that
[`just path`](language.md#from-a-text-to-a-verdict-and-its-theorems) looks through, so a scheme that
is published has its rows with no change of this command. Each says a goal as the text writes it.
The theorem of the same goal at the digest of an instance, which a release lists, has no row.

A theorem rests on each declaration that its statement or its proof names, with what is defined in
one block with it, and on what each of these names in turn. A declaration is counted from its
comment to its end, and no line is counted twice. What stands between declarations is not counted,
such as imports and the text of a module. Nor is a macro, which leaves no name in a proof.

- *Text* is the lines of the text, with its comments and its empty lines. Where a text says more
  than one scheme, each row has the lines of all of it.
- *By hand in its folder* is the lines in the folder of the scheme, and *By module* gives them for
  each module there.
- *By hand in other folders* is those in the other folders of `QuodSchemes`: `Record`, which is of
  no one scheme, and the folder of another scheme that it takes something from.
- *Data* is the lines of the modules that `just data` writes: the data of the text, and of a text
  whose rules are printed the modules of its rules too.

What stands in the other three libraries is not counted. Two theorems of a scheme share much of what
they rest on, and each row has all of it, so the rows are not to be added.

The table does not say how much of a proof its author had to find: it sorts no line into a part that
is the author's and a part that is general. And a number falls where a command generates the
structure of a proof, or a library takes a part of it, while the theorem says the same.

### The lines to read for a published theorem

`just count-lines-to-read` prints a table with a row for each published theorem: how many lines a
reader is led to who wants to know what the theorem says, and takes its proof as checked. The
theorems are those at the digest of an instance, which [a release](releases.md) lists, and those
that publish a goal as its text writes it, which `just path` looks through.

The statement of a theorem names declarations, and each of these names others: in its type, in its
value where it is a definition, and in its constructors where it is a type. All that is reached so
is counted, with what is defined in one block with it. A declaration is counted from its comment to
its end, and no line is counted twice. A theorem that is named on the way is not counted, and its
proof is not gone through. So a definition that only the proof of a theorem names has no line in the
table.

- *Form* is what the statement says of an instance: `Sound` or `Complete` at a digest, and
  `GoalPublished` of a goal of a text.
- *By hand* is the lines in the four libraries, and *By folder* gives them for each folder of a
  library.
- *Data* is the lines of the modules that `just data` writes for the schemes. In the place of the
  data of a text a reader has the text, with the theorem that
  [the code means what the text says](language.md#what-a-text-says). Of the other modules a
  statement can name the one with the types of a claim and of a witness and with the bound
  (`Stated`), and its lines are read.
- *Constants of Lean and of other packages* is how many of these the statement and the counted
  declarations name, by the package that has them. What these name in turn is not counted.

A statement that publishes a goal leads to more lines than one at a digest. It names the instance,
the relation and the goal as the text gives them, so the data of the text is reached, and what makes
the code of the verifier from it (`Quod.Description`). A statement at a digest has the digest in the
place of the instance, and says the relation and the bound itself.

The number is an upper bound on the declarations to read. One is counted where a definition names
it, whether or not the meaning hangs on it. A procedure that decides an equality is such a one, and
so is a unit of the catalogue that the scheme does not use. A law that a structure has as a field is
counted with the structure, and a proof inside a definition is gone through with the definition.

Not counted are the statement itself, which its module shows, and what leaves no name in a term,
such as a notation. Nor is what stands between declarations, such as imports, the text of a module
and a line that names variables. The rows share nearly all of their lines, so they are not to be
added.

### The native side

[The page on the native side](native-side.md) has the crates of `erat/` and what each does. What a
theorem asks of an instance and what `erat` asks of it stand side by side in
[one table](releases.md#what-a-theorem-asks-of-an-instance-and-what-erat-asks).

### Open declarations

A declaration of a library may be a hole. In that case its body is still open. [The list of
holes](holes.md) names each one and gives the form and the check; no other guide says which
declarations are open.

What is owed and not yet stated is no hole; the documentation of its module names it. Among it:
a decoder of a coin of a sequence and of a tuple from a slot, with the bias of a slot stated for
it, without which the line refuses those coin types. A coin of a primitive type is drawn over the
line where the library ranks the type's values (`Library.ranks`).

## Commands

Run every command from the root of the repository. The first build of any library fetches
the two requirements at the revisions that the manifest pins; `Quod` and its tests build no
module of them.

| Command | What it does |
|---|---|
| `just` | lists the recipes |
| `just build` | builds `Quod`; a module that logs fails the build |
| `just test` | builds `Quod` and its tests |
| `just build-demonstrandum` | builds `Demonstrandum`; the first build also builds what it imports of the requirements, which takes long |
| `just test-demonstrandum` | builds `Demonstrandum` and its tests |
| `just build-library` | builds `QuodLibrary` |
| `just test-library` | builds `QuodLibrary` and its tests |
| `just build-schemes` | builds `QuodSchemes` |
| `just test-schemes` | builds `QuodSchemes` and its tests |
| `just test-native` | compares the index of the native cases with the Lean definitions, checks the form of the sources in `erat/`, lints them, runs their tests on the committed cases, and checks that the tests fail on copies with a seeded mistake. It builds no Lean and is run by hand |
| `just cases` | builds the module that writes the cases of the native side, puts what it writes in `erat/cases/` in the place of the files there, with the examples of [the releases](releases.md) in their folders, and writes the index of all of them. It builds the schemes and no module that pins the digest of a program or of an instance |
| `just data` | builds what reads a text and writes [the module of data](language.md#the-data-of-a-text) beside each text again, and beside the texts of a list the modules of [their rules](language.md#the-rules-of-a-text). It builds none of these modules, so it runs where one is damaged. A module that it changes was not the one of its text |
| `just releases` | builds the module that writes the theorems of [the releases](releases.md) and what their digests lead to, writes both to `releases/` and checks the releases, their examples too. It builds the schemes |
| `just path FILE SCHEME NATURALS CLAIM WITNESS [SECONDS]` | takes a scheme of a text [to a verdict of the native verifier and its theorems](language.md#from-a-text-to-a-verdict-and-its-theorems). It builds the schemes and the command of `erat/` |
| `just instance FILE SCHEME NATURALS FOLDER [SECONDS]` | writes what the command of `erat/` reads of a scheme of a text at static naturals to a new folder, and says [its theorems](language.md#from-a-text-to-a-verdict-and-its-theorems) as `just path` does. It runs nothing, and builds the schemes |
| `just test-path` | runs `just path` on the three texts of the library whose schemes are deployed over a line and on others, with claims in files, with a verifier that Lean is not done with, with native tools that are not `erat`, with programs that fail and with the signals that end a program, and compares the code of each exit and what is said, and that no file is left. It runs `just instance` too, and `erat` on a folder that this writes. It builds the same |
| `just test-faults [PART ...]` | makes each [known fault](#known-faults) in a copy of the file that has it, and asks that the check that is to refuse it does. With parts of names it tries those faults alone. Build the libraries first, since a check of a text or of a module of Lean builds what it needs of them |
| `just measure-native [TURNS]` | times what `erat/` runs beside [the programs written by hand](native-side.md#programs-written-by-hand), in 15 turns where none are given, and prints two tables. It sets no bound on a time and changes no file |
| `just measure-lean` | times [verdicts in Lean](native-side.md#programs-written-by-hand) at claims of three sizes, and prints a table. It builds the schemes and the command of `erat/`, sets no bound on a time and changes no file |
| `just count-lines` | counts [the lines that each published theorem rests on](#the-lines-under-a-published-theorem) in the folders of the schemes, and prints them beside the lines of the texts. It builds the schemes and changes no file |
| `just count-lines-to-read` | counts [the lines that the statement of each published theorem leads to](#the-lines-to-read-for-a-published-theorem), an upper bound on the declarations to read to know what it says. It builds the schemes and changes no file |
| `just check` | runs the public tree guard, checks document links, fragments and reachability, checks tracked and trackable Lean sources for logging commands, for the 1,000-line limit, which does not hold of the modules that `just data` writes, and for a public name that two modules declare, compares holes with [the list](holes.md), checks for unlisted compile-time code in libraries, runs the import and package checks of `just check-layers` and the hashes of `just check-digests`, compares the Lean definitions that the native cases rest on, and the cases, with [their index](#tests-of-the-native-side), asks that the programs of the schemes are among the cases with the digests that are pinned and that a case has each digest that a scheme publishes, compares the SHA-256 of each text with the one in the module of its data, asks that a test compares the two, asks for a theorem [of one form](language.md#what-a-text-says), in which the code means what the text says, and runs the rules for [the bytes of a proof](proof-bytes.md) on the examples of [the releases](releases.md) and of the cases. These are source checks. The kernel checks the proofs |
| `just check-layers` | checks the import layers, private openings, transitive dependencies of the generic goal and the approved statement of the opened entry, what the published statements import in public, independence of the two proofs, imports and target roots of the axiom audits, and membership of all modules in the package's default targets |
| `just check-digests` | computes the digests that the theorems of [the releases](releases.md) name again with Python's `hashlib`: through the sequences of bytes in the `items.txt` of a release, each record, each part and each node that a node names. An item missing, changed or left over is refused, and so are releases whose theorems are not those that the audit reports |
| `just modules` | prints every module of the libraries and their tests with the first line of its module text, by folder |
| `just check-sandbox` | builds the default targets, which are the four libraries and their tests, inside the toolchain's sandbox and replays every declaration through the kernel (`lake check`), which says what axioms they rest on. A declaration that was added without the kernel's check is refused here and nowhere else; so is any hole, so it passes only while no hole is open. It takes minutes and needs `bwrap` |
| `just check-together` | builds the default targets and has Lean import all their modules into one environment, which `lake check` does before it replays a declaration. It fails where two modules declare one name, but for a theorem that both state alike, which Lean takes for one. It takes seconds after a build |

## When a program changes

A change to the code of a scheme's verifier or prover changes its digest, and then
`just test-schemes` refuses the pin of `QuodSchemesTests.<scheme>.Digest` without saying the
new digest. Where the data of the scheme is written from a text, change the text and run `just data`
first. Then, in this order:

1. Run `just cases`, which puts the programs among the cases of the native side. It builds the
   modules `QuodSchemesTests.<scheme>.Programs`, which name the programs and pin nothing, and
   writes all its files. Then it exits with an error that says the digest of each program whose pin
   is another.
2. Put these digests in `QuodSchemesTests.<scheme>.Digest` and build that module, where the kernel
   computes them again. `just check` refuses a pin that is not the digest of the program in the
   cases.
3. Where the scheme has a test of its instance, build `QuodSchemesTests.<scheme>.Instance`. It
   imports nothing that names a digest, and its refusal says the new digests of the scheme's
   instances. Put them there. Where the scheme is published, as `OpenedEntry` is, put them with
   those of the programs in `QuodSchemes.<scheme>.Published` and
   `QuodSchemesTests.<scheme>.Published`, where the kernel computes them again. `SumCheck` has them
   in `QuodSchemes.SumCheck.Released` alone, and `just cases` writes the new ones to the examples of
   its release. `just check` refuses the digest of an instance that a scheme publishes and no case
   has: each is one of `instances` in `QuodSchemesTests.Support.ReleaseCases`.
4. Where the scheme is published, put the new digests in the report of the published theorems in
   `QuodSchemesTests.Axioms`, and run `just releases`.
5. Run `just test-schemes`, which builds the audit and what the steps before it left out.

The digest of an instance moves also with the pins of its deployment: with what a unit declares, and
with the digest of a unit's meaning. Then the steps from the third on are needed, and `just cases`
before them. A published theorem at the digest that was is a theorem about the instance that was.

## Tests

A test is a `#guard` in a test library, or an `example`
that the kernel checks: it runs when the module is built, says nothing when it holds and
fails the build when it does not. A test module names what it runs
by `meta import`, because the code runs while the module is elaborated; a test that the kernel
checks (an `example` closed by `rfl`) needs the plain `import` beside it. Where the two sides
of an equation are computed but the elaborator's own comparison is slow, or does no arithmetic
because a variable stands in the term, a test closes it by `kernel_rfl`, which leaves the
comparison to the kernel. Two equal computations that speak of what is not known, as a value of a
variable or what a variable interpretation gives a function, need not come to one term.
`kernel_cases` proves that they are equal: where one of them stops at such a value, it has a proof
for each constructor of the value. Two loops of a number of rounds that is not known it compares
round by round, and two numbers in which a variable stands as sums of products. Where one of the two
loops is that of a text and the other is not, it takes a value that the rounds pass on as one of the
type that the text gives the name, which can be another before each round. It names the laws of
these, and a test that needs them imports `Demonstrandum.Semantics.Loops` and
`Demonstrandum.Semantics.Types.Size`. `text_says` proves with it that the code of a text means
[what the text says](language.md#what-a-text-says), and says of which definition, relation or
program of a protocol it does not. It refuses a statement that assumes something, and one of other
code than the data has. These are tactics of the tests, and `just check` refuses a source of a
library that declares one. In the proofs of a library `decide +kernel` decides a proposition with
no variable in it, and `cbv` computes a term that has one, as a program that projection gives at an
open width. To run one module's tests: `lake build QuodTests.Bytes.Frame`.
A test module lies under the name of the folder or the module of the library that it tests
(`QuodTests.Bytes.Frame`, `DemonstrandumTests.Theory.Line`). What tests share and is no
test lies under `Support`: what a test expects of a reading, the tactic of a computed
meaning, the commands of the test of axioms, formats for the tests, and the fixed function
that stands in place of the line's hash, whose coins do not depend on the root. A text that is a
scheme of the tests lies there too, in a folder with its data and the test that ties the two
(`QuodSchemesTests.Support.UnevenBlocks`, `QuodSchemesTests.Support.LateOpenings`).
`just check-layers` refuses a test module anywhere else.

`DemonstrandumTests.Axioms` asks the kernel what every theorem and definition of the compiler and formal
library rests on, and lists the ones that rest on a [hole](holes.md): a pull request that fills a hole, or
that states a theorem over one, changes that list.
It asks every declaration that a module of the
libraries gives its importers, a part that Lean generated among them; a private declaration is
known through what is over it, and by the sandboxed check. It also checks that no module derives an equation
of the interpreter's recursion: a proof rewrites by one step of it
(`Demonstrandum.Semantics.Steps`) and does not unfold it, and the same of the cost of code
(`Demonstrandum.Semantics.Cost`); and that no name is declared by two modules of the
libraries. `QuodLibraryTests.Axioms` checks the unit declarations and interpretations.
`QuodSchemesTests.Axioms` covers all modules of the schemes, including the two
final goal theorems. Two of its audits ask of every published theorem which programs it is stated
over, so whoever publishes a scheme is asked the same. The first reports, by their names, the
programs that the theorems share with what the provers of the library are made of
(`#published_shared_programs`, `QuodLibrary.provers`). What a prover runs of a commitment is of that,
as what makes the prover of a transport is. A verifier runs each program of the report, and whoever
adds a name to it answers for the same. The second lists the places at which a program can stand
under the theorems, by the fields of the types that they are stated over
(`#published_places_of_code`): so a unit that is given a place for a prover's program is seen there,
whatever the program is called.

What the two audits do not see is a copy: a program of a prover that is written again under another
name, and that a unit makes and drops. Under the meaning of the unit the digest of the meaning is
another then. Under its record nothing tells it.

The sandboxed check imports the modules of the libraries and of their tests into one environment,
which holds a name once. No suite does so, and `just check-together` does. `just check` refuses a
public name that two of them declare, with no build, and does not see the names that Lean makes. A
command that is written in Lean is therefore the function `main` below the name of
its module, as in `QuodTests.Cli.WriteData`, and `scripts/run_main.py` builds the module and runs it.

The source checks require the `module` header, a directory
per name component above the file, direct audit imports, and a `#rests_on_holes`
command naming each library root. The commands run when the suites build.

### Tests of the native side

`just test-native` compares the crates of `erat/` with Lean on the cases that `just cases` writes.
[The page on the native side](native-side.md#tests-of-the-native-side) says what each file of cases
holds, how the modules that the cases rest on are found, and what their index does not tell.

### Known faults

`just test-faults` tries faults that protocols, proofs and programs of this kind are known to have
had. `scripts/known_faults.toml` lists them. An entry says what the fault is, where one of its kind
was found or is described, what is changed for it in one file, and the check that is to refuse it,
with a part of the line that the check writes then. It says too what the refusal shows:

- `the text is refused`: `just instance` makes no instance of a text with the fault, and says why;
- `a theorem is lost`: `just instance` makes an instance, and finds a goal of the text that no
  theorem says of it, or a module of Lean with the fault does not check by itself (`lake lean`).
  This does not say that the goal is false;
- `the program is not Lean's`: a test of `erat/` that compares it with the cases that Lean writes
  fails.

A text or a module with its fault is written to a folder for temporary files. The sources of `erat/`
are copied to `erat/target`, once for all faults. The recipe fails where a check passes, where it
says something else, and where it does not pass with nothing changed. `scripts/check_faults.py` says
the form of an entry.

A mistake that `just test-native` seeds asks of the tests of `erat/` whether they see one point of a
source. A known fault is taken from elsewhere, and names the one check that is to see it. In a
source of `erat/` it is made by one of these mistakes, which its entry names.

## CI

The workflow `Check` runs these source checks of `just check`: the public tree guard, the documents,
the Lean sources, the holes and the import layers. It runs neither the digests of the schemes'
programs, nor the check of the [releases](releases.md), nor the rules for [the bytes of a
proof](proof-bytes.md), nor the index of the native cases, nor the comparison of the texts with
their data, which `just check` runs locally. It runs on a self-hosted runner for a pull request into
`main` or `next` and for a push to either, builds nothing and runs no native test. Run the affected
libraries and tests locally, `just check` for every change, and `just test-native` for a change of
the canonical bytes, of the meaning of code, of a unit's functions or of `erat/`. A change to shared
semantics should include all four test suites and, when the sandbox is available and the hole list
is empty, `just check-sandbox`. Report the checks and any missing validation in the pull request.
The build audits recorded axioms. The sandbox check also replays declarations through the kernel.
