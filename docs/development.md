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
| `releases/` | [what is released](#releases): for each text with released schemes their published theorems, the bytes behind the digests of these, and proofs as examples, written from Lean |
| `erat/` | [the native side](#the-native-side), a Cargo workspace: what reads code in hand from its canonical bytes and runs it, and the cases that Lean writes for its tests |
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
use of the deployment. The texts of the repeated round, of the equal ratio over the line and of the
opened entry make these choices (`Rounds.choices`, `Line.choices`, `Entry.choices`), and the
instance of a scheme is made from that value. The equal ratio over the line has instances at other
numbers than those of its text, so its `Spec` has the choices as a function of the numbers
(`choices`), and the instance that is published is proved to be deployed as the text chooses
(`closed_p25519`). Closing the choices at a list of records and a capacity writes a pin for each
use: the digest of what its unit declares there and the digest of its unit's meaning. What closing
refuses is in the text of its module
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
one where a command decides a premise. A deployment holds one field at most: the arithmetic declares
the same keys at every use, so closing refuses a second one. A scheme over two fields, such as the
scalars of a curve and its base field, has no deployment with this version of the unit.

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
the unit and is [given out](#releases): from then on a change that gives the unit another meaning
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
[native side](#the-native-side) compare the two. The command `#language_recorded` in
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
| `EqualRatio` | equal ratio over a field, with the transcript as the proof |
| `EqualRatioLine` | equal ratio over a presented field, deployed over the line: its data, programs and admission, its two goals, and what is published of it at a prime modulus |
| `Schnorr` | the Schnorr signature over a group of prime order: no model covers its goal |
| `RepeatedRound` | a round called in a loop, deployed over the line |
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

Start with [selected goals](selected-goals.md). In `EqualRatio`, the text `equal_ratio.quod` says
the protocol, its two checks and the relation, and `Datum` is [the module of its
data](language.md#the-data-of-a-text), which `just data` writes. `Spec` states the goals and fixes
the checked scheme and the assembly, `Generated` takes from projection the programs of the roles
and gives the scheme's verifier and prover over them, and `Installation` proves that the request
denotes this model at both positions.
`Code` and `Services` connect the interpreter to the experiment. `Protocol` gives the mathematical interaction.
`Soundness` and `Completeness` prove the two statements separately.
The layer check requires each proof to reach the approved statement and
refuses a dependency on the other proof through any number of imports.
It checks each scheme specification, including files below `Spec`, against
the list of approved statements and the modules they are allowed to read.
Both proofs still depend on the shared scheme datum and the generated programs, which include the
prover. In `Schnorr`, the text `schnorr.quod` says the generation of a key, the signing of a
message, the relation and the extraction of the secret, and `Datum` is the module of its data.
`Spec` states the goal of unforgeability with its reduction to the discrete logarithm, and fixes the
checked scheme and the assembly. The template of unforgeability prepares the goal's game, but the
reduction names a generic part that the registry does not have, so no model covers the goal and its
statement is false; the tests show each of the three.

Three of the schemes over the line, `EqualRatioLine`, `RepeatedRound` and `OpenedEntry`, have their
programs in Lean, in one form. `Generated` defines the hearer, the decision and the program of the roles that
speak as what projection gives of the text's protocol (`stagePrograms`), and over them the verifier
and the prover, the wrappers of the line around the three (`verifierCode`, `proverCode`). `Code`
says what the programs mean; in `OpenedEntry` what the prover's program does is in `Speaker`.
`Spec` writes the deployment over the line that the goals are stated at (`overLine`). That it makes
this verifier and this prover, at the types that the games write by, is `programs`. For the two
schemes without a commitment `Installation` proves it, and holds the data that the library's
theorems about the line start from (`lineDeployed`, `lineProved`). In `OpenedEntry` it follows in
`Instance` from the record of the text (`Quod.Datum.Scheme.prover_of_made`).

None of the three writes a program out. What a program means is proved in one of two ways. A law of
descriptions says it of every description, at every number of rounds: the program of a group of
roles is the run of the group (`ResolvedDescription.roleProgram_run`), the hearer is the hearing of
the description (`hearing_code`) and the decision, read as deciding, is its decision fold
(`roleDecision_code`). Or `cbv` computes the program that projection gives, and its meaning at a
claim is computed from there. That needs a fixed number of steps, and it gives the values that a
proof goes on with.

In `EqualRatioLine`, the text `equal_ratio_line.quod` says the scheme, and `Datum` is the module of
its data. The text holds a protocol whose
verifier draws the coin, a field element, with the check and the relation of `EqualRatio`. It chooses
the line at a slot of 64 bytes and the integers modulo `2 ^ 255 - 19`, and it states the two goals.
`Spec` takes these from the data. It fixes the vocabulary at every width, the number of bytes of the
line's one slot, and the checked scheme with its two goals at every width and number of elements.
It writes the deployment that the goals are stated at, and says that its purpose, its format and its
slot are those of the choices (`chosen`), and that at the numbers of the text the choices and the
goals are those of the text (`said`). It holds the
library of the arithmetic unit, at a field as it is presented, and of the transport unit, the
assembly, and the statement over the assembly's registry. The programs of the roles are the same at
every width. `Installation` proves, at every width and every presented field, the installation of
the assembly, the admission of the scheme, that the model covers both goals exactly where the bytes
of a slot reduce to the number of elements, and what the statement says. The checks that compare
sizes do not compute at an open width: they are premises (`Decided`), which the kernel decides at
each width. `Code` computes the meaning of each program on a claim. `Hearing` reads the
programs at the wire: what the verifier hears and accepts, the prover's program as a speaker whose
one own operation is the draw of the nonce, and what the line asks of a scheme beside its games: one
block of coins, a slot that gives them, and bytes that read back. `Completeness` proves the goal
of completeness: the line's theorem reads the prover's program with its nonce taken from a tape,
and at every tape the response passes both checks. `Soundness` proves the goal of soundness: the
verifier's two programs, read at the wire, are round by round sound, since at a claim with no
witness and a commitment at most one coin has a response that is accepted.
`Instance` closes the scheme's choices of a deployment at the library's catalogue, at every slot of
some bytes, and at every modulus and number of bytes of an element that the unit takes, and shows
that the model of the deployment is the scheme's over the integers modulo a prime, and that the
catalogue makes of the choices the deployment of the goals (`overLine_chosen`). `Published`
states the soundness and the completeness of the instance there, each from the goal
(`Demonstrandum.Publication`), and both at the digest of the instance over the integers modulo
`2 ^ 255 - 19` at a slot of 64 bytes, with no premise (`sound_p25519`, `complete_p25519`), and says
that these are the goals of the text as they are written (`Demonstrandum.Publication.Goal`).
The tests decide the premises at slots of 8 and of 64 bytes, run both programs at bytes over the
integers modulo `2 ^ 31 - 1` and `2 ^ 255 - 19`, with the proofs that are refused, and state both
goals over the integers modulo `2 ^ 31 - 1` at a slot of 8 bytes, and there both published
statements at the digest of the instance. They show that the statement tells its field: the instance
is sound and complete over the integers modulo no other number. In
`QuodSchemesTests.EqualRatioLine.Verdict` the kernel decides verdicts of the published instance over
the integers modulo `2 ^ 255 - 19`, on the bytes of claims and of a proof.

In `RepeatedRound`, the text `repeated_round.quod` says the scheme, and `Datum` is [the module of its
data](language.md#the-data-of-a-text), which `just data` writes. The text holds a round, a protocol
of its own at a top value that hears a value below the size, one more than the top value, and draws
one, and compares the two by the bytes that the core writes of each with the core's equality of data
at bytes; and a protocol that calls the round in a loop over its first natural, each round at the
claim that the round before outputs and at the top value, its second natural, with a told check of
the last claim. It chooses the line, and it states the two goals.
`Spec` takes these from the data, and fixes the checked scheme at every count of rounds and top
value, the deployment that its goals are stated at, the library of the transport unit alone and the
assembly, and the statement over the assembly's registry. `Protocol` names what the scheme exports,
the round and the loop of rounds,
proves what the check of a round means, and gives the relations of the two goals. `Round` is the
author's part of the round. Its wire, its hearing and its decision are read off its description
(`Source/Round` of `Demonstrandum`), so the module says what the decision gives, from what the
check means, and gives two conditions with one error. That the code is this round, and what the
loop asks of it, are the library's theorems for a plain round. `Loop` composes the protocol from
its round by the
rules of what a run follows, at answers fixed beforehand since the decision asks no message: the
loop of calls follows the rounds of the round by the rule of a
loop at the rule of a linked call, the protocol follows its part, the rounds, the told check of
the last claim and the shared output, and its interaction agrees with that part by the rule of
the root. It carries the round's export, the author's part as an export of the code, across the
loop and the root, with the error of a round,
and gives the protocol's tallies from its round's, at every count: as many blocks as rounds, one
coin a block, and naturals below the size alone heard. It shows that a value is heard first.
`Speaks` proves that the protocol's prover passes the protocol's detailed interaction with no
error at a true claim, at every count and top value, from the description alone: a round's
prover is a value said and a coin awaited at the wire, which pass the round by the rules of a
speaker against a round (`Source/Round/Speaks`), and the loop of calls passes the rounds
by the rules of a loop and of a call of a speaking group.
`Code` has what the programs mean from the laws of descriptions, since the count of rounds is open.
`Installation` proves the installation of the assembly, the admission of the scheme at every count
and every top value, and the coverage of its two goals at every count and every top value whose size
the line's slot of one byte reduces to.
`Soundness` and `Completeness` prove the two goals separately, at every table of the line, at
every count and every top value whose size the slot reduces to, through the line's theorems, and their
statements at the scheme's assembly; neither imports the other. `Soundness` reads the record of
soundness, which the library's theorem for the two generated programs of a description carries
from the protocol's export (`Exported.programsSound`); `Completeness` reads the bound of
`Speaks`: the program of the speaking group means
the run of the protocol's prover, so read at the wire it fails the hearer and the decision with
no chance at a related claim, and the hearer hears only naturals below the size on the way to
an end, which read back from their chunks. The deployment makes the scheme a sender, whose
speaking group takes a value below the size as its witness, which is the relation's, so the
calling convention of the prover holds. The two goals rest on no hole: the program of the
speaking group and the hearer are read through the tie of a program to the run of its group, and
the decision through the tie of its code to the decision fold. The tests compute
the program at one round and at two, and show that it does not pass at the false claim.
The error of soundness is the queries and the
rounds each at one in the size times the ratio of the bias of a slot, seventeen sixteenths, at
most one half where seventeen times their number is at most eight times the size; the error of
completeness is zero.
`Instance` holds the scheme's choices of a deployment closed at the library's catalogue, which makes
of them the deployment of the goals (`overLine_chosen`), and the instance at every count and every
top value, with what the scheme's relation computes. `Published`
states the soundness and the completeness of the instance at two rounds and challenges of a whole
byte at its digest, each from the goal at the scheme's assembly (`Demonstrandum.Publication`), and
says that the two are the scheme's goals as they are written (`Demonstrandum.Publication.Goal`).
The tests show the same
at other naturals, the instances of which nothing is published, and that a verifier that accepts
everything satisfies no such statement of soundness, nor the scheme's verifier with a prover that
says nothing one of completeness. They show which goals are not published: that of soundness with an
error that leaves out the rounds, which a player that guesses a challenge beats, or with a relation
that holds of every claim. One test is of a slot with no room for a challenge
(`QuodSchemesTests.RepeatedRound.NoRoom`): the record makes no instance there beside the library's
provers, and one beside a unit that says falsely that every coin is drawn. Soundness holds of that
instance, and its verifier accepts no proof.
In another test (`QuodSchemesTests.RepeatedRound.Verdict`) the kernel
decides verdicts of the instance on the bytes of a claim and of a proof. A run of its game ends with
the verdict where each answer that the verifier was given is that of the function that the
deployment names, and one answer of another function may give another verdict. From the state that a
run with another answer leaves, the verifier has no run on the same claim and proof in which each
answer is that of the named function. On another claim it may have one: a player of the game can run
the verifier by itself on the false claim and leave a state with other answers from which the
verifier has a run on the true claim that ends with the verdict.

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
theorems are those at the digest of an instance, which [a release](#releases) lists, and those that
publish a goal as its text writes it, which `just path` looks through.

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

`erat/` is a Cargo workspace: a second implementation of what a compiled program needs to run.
Nothing of it is proved. [Its tests](#tests-of-the-native-side) compare it with Lean's definitions
on cases that Lean writes.

| Crate | Folder | Holds |
|---|---|---|
| `erat-code` | `code/` | code in hand as data, with the reader and the writer of its canonical bytes |
| `erat-run` | `run/` | the interpreter of code in hand, the formats of values at bytes, and the functions of the core and of the units |
| `erat` | `tool/` | deployments: the units that a program takes its functions and its hashes from, and the rule by which an operation becomes the input of a hash; the samples of a prover; programs and instances of schemes from a release, each by its digest; and the command `erat` |
| `erat-cases` | `cases/` | what the tests of the others share: the cases that Lean writes and what reads them, and makers of programs, uses of units, releases and runs of a command |
| `erat-by-hand` | `by-hand/` | [five protocols as a person writes them](#programs-written-by-hand), to be timed beside a run |

No crate has `unsafe` code, and the first two use no standard library. The workspace depends on
`num-bigint` and `num-traits`, since a natural of code has no bound, on `sha2`, an
implementation of SHA-256 that is not Lean's, and on `getrandom`, which gives the random bytes of
the operating system. `erat-by-hand` alone has `fiat-crypto` too, and nothing that makes or checks a
proof for a user depends on it.

**The reader** (`erat-code`) gives code in hand from its canonical bytes and back (`decode`,
`encode`). Each type is one table (`code/src/code.rs`) with the order of its fields and the tags
of its cases, from which the type, the reader, the writer and the names come. The tests ask for
the feature `words`, which gives the names of what a tree holds and is off for a user of the
crate.

It gives the answer of Lean's reader on all bytes but one kind: it refuses code that is
nested deeper than `erat_code::DEPTH`, 128 levels, which bounds its stack. Each record and each
case that stands in another counts as one level, so 61 branches in each other are read, each a
statement in a body, and 124 fillers in each other; the programs of the schemes are at most 22
levels deep. Lean reads deeper code. Here such code is refused, with a reason of its own
(`TooDeep`), and is never read as other code.

**The digest of a program** names it in a [release](#releases). `Quod.Codec.Digest` defines it: a
SHA-256 for each definition and each package, and one for each of them in use, over a record that
names by digest what it is made of (`erat_code::Node`). The bytes of each say which kind of item
they are (`erat_code::ItemKind`). The tool is given a digest, which a test of a scheme pins
(`QuodSchemesTests.<scheme>.Digest`) or the record of an instance names (`Quod.Codec.Instance`), and
takes the program from the items with these SHA-256 (`tool/src/release.rs`, `Release::program`). So
it runs the program that was hashed, or two sequences of bytes have one SHA-256.

**The interpreter** (`erat-run`) runs code in hand at naturals on arguments, each the bytes of a
value of its type, and gives the bytes of the result (`Program::run`). `run/src/machine.rs` follows
`Demonstrandum.Semantics.Spec.Eval` form by form. A run of code that Lean's check accepts ends as
the meaning does, with a result, a rejection or a stop, or it is refused with a reason (`Refused`),
or it is not run to its end for want of something that the machine is to give, such as memory
(`NotRun`), or of a sample (`NoSample`): none of these three says what the program means. It is
refused where a value is above the limit that the caller gives (`Limit`), where bodies are run in
each other deeper than `erat_run::DEPTH`, 128, where packages hand on a type of more than
`erat_run::TYPE_DEPTH`, 128, levels, where the code declares what no unit in use declares alike,
where an instance binds a primitive type that none declares, and where nothing answers an operation.
The declarations are compared before anything is run. What no package of the program provides is
answered by the caller (`World`).

The limit is one number: the most bytes of a natural and of a string of bytes, the most items of
a sequence and the most rounds of a loop. A value that is read from bytes in one step, an argument
among them, the reply of a hash and a sample have no more items than that in all their sequences
together. Of a primitive type and of a type of bounded naturals the limit is asked before a value is
made, of the greatest natural that a value may have and of the bound, so it refuses each value of
the type or none. Of the arguments of each unit in use it is asked before anything is read. A run
makes each value with the limit at hand, and what is surely above it, such as a power of two
at a long exponent, is refused before it is computed. The equality of two types may be above the
limit too, as where the bound of one is such a power: then the run is refused, and the types are
not taken for different ones.

The limit is for what an argument may say, which is how long naturals and strings are. It bounds
neither the memory nor the time of a run. These are the program's and its units': the code and its
naturals say how many values it makes, of what types, in how many rounds, and over how many places a
sum in a size goes, and the arguments of a unit how long its functions and the test of a value take.
To read an element of `prime_group` is to take a power by the order, for each element that a claim
or a proof has. Its time goes by the bits of the order and by the square of those of the modulus: it
is eight times as long where both have twice as many, and may be hours where both are far below the
limit. A value takes forty bytes beside what it holds. A sequence that is made of naturals below
256, such as a digest, holds one byte for each, and any other holds a value for each item; it holds
values still where an update leaves nothing but such naturals in it. A program can make many values
in one step, or one that holds another twice at each of many levels; such a run takes long, or ends
for want of memory without a result. The two depths bound the stack: 2 MiB hold a run of checked
code, in a build without optimisation too.

The interpreter asks nothing of the check, so it is for code that Lean has checked: a run of code
that the check refuses may end otherwise than its meaning, and may exhaust the stack.

**The units** (`run/src/unit.rs`). What a unit declares at a use is data: its types, functions and
operations, and all that they are written over. Its record in Lean gives them
(`Quod.Datum.UnitRecord.declares`), and a [release](#releases) has them under the digest that the
pin of the use names. So an operation needs nothing here but the hash that the use names. A kind of
messages is declared by no unit: the commitment that serves it holds it in the record of the
deployment, and a program that takes a kind is to have it in the same words. A unit that declares no
function and no primitive type, as the commitment in the clear, is run with no line of Rust that
speaks of it: what a commitment computes is in the code of a program. What no data gives
stands in a row of `erat_run::LIBRARY`, which is found by the name and the version of the unit: a
function for each that the unit declares, and the primitive types at the arguments of a use, which
are to be those that it declares there. A unit that declares a function or a primitive type and has
no such row is refused. The row holds the digest of the meaning that its functions are written for,
as the unit's record in Lean has it (`Quod.Datum.UnitRecord.meaning`), and a use whose pin names
another is refused. Where that digest changes, a test fails until the row has the new one: whoever
writes it there reads whether the functions still have the meaning.

**The values of a primitive type** are known by naturals (`erat_run::Primitive`). The row of the
unit gives the number of bytes in which each is written, the low byte first, and which naturals are
values:

- each below a size, the rank of its value, as a presented type has it in Lean
  (`QuodLibrary.Arithmetic.Presented`). A coin and a sample of such a type are drawn by the rank.
- those below a size that pass a test, for a type of Lean that has no ranks
  (`Demonstrandum.SuppliedType`). Bytes of another natural are refused as no value of the type, in a
  claim, a witness and a proof alike. Such a type has no coin and no sample, and is declared so.
- each that the bytes hold, for such a type whose values are all the strings of so many bytes.

A use is refused where no natural is below the size, or where the bytes do not hold each that is.

The unit `arithmetic` has one type, the field, with ranks, and takes both numbers from its use. It
computes with ranks modulo the first number, so its elements are the integers modulo that number.
The element of a natural is the remainder of the natural. An inverse is found by the extended
algorithm of Euclid, and where an element has none it is zero, as in Lean
(`QuodLibrary.Arithmetic.inverses`): the modulus may be no prime.

The unit `prime_group` has two, and takes four numbers: a modulus, an order, and the bytes of an
element and of a scalar. The scalars are such a field modulo the order. An element of the group is a
residue below the modulus whose power by the order is one, which is tested; zero is none. The sum of
two elements is the product of the residues, and the multiple of an element by a scalar is the
power. The time of a power tells of the scalar, which may be a witness.

The units `tree` and `flat` have one, the digests of a use, each a string of as many bytes as the
use says, one at least. A program asks the hash at digests that are sequences of bytes, and says
a digest as a value of the type, whose format is the bytes: the format of a sequence takes two bytes
for each byte from 128 up. The two functions of the unit go between the two. The type and the
functions stand under the key of the use, as the operations of the unit do.

Whether the modulus of a field is a prime is not looked at here, and of a group neither whether the
two numbers are primes nor whether it has as many elements as its order. A theorem over them asks
for it.

**The rule of a hash** (`tool/src/rule.rs`). An operation of a unit whose use names a hash is
answered by that hash at one sequence of bytes: the frame of a tag, which is the number of its bytes
and then the bytes; each argument in pieces; the static naturals and types of the operation; and
the number of bytes of its reply. The tag is the key of the use, the name of the unit and its
version, the arguments of the use, and the key of the operation, as the data of the deployment has
them (`Quod.Datum.UnitUse`). Whether an operation has an input is decided at the types that it is
asked at: where an argument may hold a handle, or the reply is not bytes, it has none and is
refused. An argument that is bytes is taken as these bytes, and another one as the bytes of its
format. That is the format of profile 0, whatever profile the deployment has for the bytes of its
claims and proofs: the profile is a part of the rule. Closing and `erat` take no other.

In Lean the rule is `Demonstrandum.HashRule.input`. Each part of an input ends where its own bytes
say, so no input begins another (`Demonstrandum.HashRule.eq_of_prefix`): where the input of an
operation is the beginning of the input of another, the two are one operation of one use. This holds
of all operations of a deployment at once, wherever the format of each argument tells its values
apart. A hash that takes its input from the front, as SHA-256 does, would otherwise let the reply at
one input tell of the reply at a longer one.

An argument in pieces is 127 bytes after their number as long as there are so many, and then what is
left, which may be no byte, after the number of these. So the number of all its bytes does not stand
before them. Where a line goes on, the full pieces that it has stay at the front of the input, with
the tag before them, and nothing that stands there tells the static values or the reply
(`Demonstrandum.HashRule.write_of_front`). So a hash that takes its input from the front goes on at
the next question of a line from where it was. In `erat` the world of a run keeps for each operation
its first argument at the last question and the state of the hash behind the full pieces of that
argument (`Front` in `tool/src/rule.rs`). Where the first argument of the next question begins with
these pieces, no byte of them is hashed again, and elsewhere the hash begins again. The two are
compared by their bytes where they do not stand in one place, so what a world answers does not say
what it was asked before.

The line of a proof has the whole claim in it, goes on with each message and is asked at each block
of coins. It is hashed once in a run, where the run holds it. A message is put behind it in the
buffer in which it stands, so it is not copied for that (`Text::then` in `run/src/value.rs`). A
string is a part of such a buffer and keeps the whole of it, which is no longer than the limit.

The items of a reply are the bytes that the hash gives, in order (`Demonstrandum.HashRule.reply`).
The strings that are as long as the input says give a value, no others do, and each value is given
by one of them (`Demonstrandum.HashRule.exists_reply_iff`, `Demonstrandum.HashRule.reply_from_one`).
So a hash that gives each string as often as each other one gives each value as often as each other
one.

One hash is known by a name, `sha2-256.mgf1`: MGF1 of RFC 8017 with SHA-256, which is the SHA-256 of
the input and a counter of four bytes for each 32 bytes of the reply, so it gives 2^37 bytes at the
most. The functions that are known stand with their names in `Demonstrandum.HashRule.functions` in
Lean and in `HASHES` in `tool/src/hash.rs`, and a test compares the names and the numbers of bytes.
A name that is not known answers nothing: there is no case of it, and `erat` refuses it. What a use
answers to an operation of its unit, from the input to the value, is
`Demonstrandum.HashRule.answer`, and the cases are written with it. That the function in Rust is the
one in Lean is not proved: the cases compare the two at each hash that they ask. A statement asks a
random function instead, and that a hash at these inputs is as good as one is assumed and not
proved.

What is published of an instance asks that the hash of each use answers every operation that its
unit declares, and that the declarations show it (`Demonstrandum.HashRule.answerAll`): the arguments
of each hold no handle, at whatever types the operation is asked, and each writes the number of
bytes of the reply as a number, which is at most what the hash gives. A unit that declares no
operation needs no hash. `erat` asks the same of the deployment of an instance (`Hash::answers` in
`tool/src/hash.rs`) and refuses the instance where it is not so.

A hash whose input is elements of a field, and no bytes, has no name here. How an operation becomes
such an input would be another rule beside this one, with laws of its own.

**The samples of a prover** (`tool/src/sample.rs`) are drawn from random bytes that the caller gives
(`Random`), such as those of the operating system (`System`). A natural below a bound is drawn from
as many bits as the greatest one has, and drawn again where it is not below the bound; where 256
draws give none, or the source fails, the run ends without a sample. So each value is as likely as
each other one, whatever was drawn before it, as a sample is in Lean
(`Demonstrandum.Sampling.draw`). That rests on the source: each string that it gives is to be as
likely as each other one of its length, whatever it gave before. A verifier has no source: its world
answers hashes alone. Nothing hides a sample or a witness from one who measures the time of a run or
reads its memory: the arithmetic of `num-bigint` does not take the same time for each value.

**The command `erat`** proves and verifies with files. In `erat/`,
`cargo build --release --locked --package erat` makes it, as `target/release/erat`:

```
erat verify --release DIR --instance 0x… --claim FILE --proof FILE [--limit BYTES]
erat prove  --release DIR --instance 0x… --prover 0x… --claim FILE --witness FILE \
            --proof FILE [--limit BYTES]
erat show   --release DIR --instance 0x…
erat check  --release DIR
erat help
```

| Code of the exit | Means |
|---|---|
| 0 | the proof is accepted; of the other commands: it is done |
| 1 | the proof is rejected; of `prove`: this claim and this witness give no proof that is accepted |
| 2 | nothing is decided, and the reason is given: a digest that the release does not have, bytes that are not canonical, a language, a format, a unit, a pin or a hash that is not known here, a hash that does not answer all that its unit declares, a claim that is no value of its type, a file or a value above its limit or above what this machine holds, or other words than the commands take |
| 3 | a file is not read or not written, what is done is not said, the system gives no random bytes, or a program stops or faults |

Any other code is no answer: the command itself came to an end without one, as where the system has
no memory for it. A verdict and what is done are said on the output, and a refusal and a failure
among the errors. The path of a file and a key of a record are said in quotes, with what is not seen
in them written out, so neither says anything in the place of the command.

Of a [release](#releases) the command reads `items.txt` and `theorems.txt` (`tool/src/release.rs`),
each of 64 MiB and 65,536 lines at the most. A name in it has ASCII characters that are seen and no
other, so that no name looks like something else. An item is taken by its SHA-256 alone, from the
digest that is asked for on, so what a digest leads to is what was hashed for it. The digest to ask
for is the one that stands in the statement of the theorem. The folder of an instance that is not
released is written by [`just instance`](language.md#from-a-text-to-a-verdict-and-its-theorems),
with no theorem in its list.

`check` is given no digest and begins at those that `theorems.txt` names. It asks that each theorem
leads to an instance that is served, that each of completeness leads to a prover of it, and that no
item is left. It runs no program, but it reads the types that the programs take at the naturals of
the instance, so how long it takes rests on the release. It says what [no command
asks](#what-a-theorem-asks-of-an-instance-and-what-erat-asks) of an instance, and that the theorems
are not looked up in Lean. It tells each instance that no theorem of soundness is named for, as
`show` does.

An **instance** (`tool/src/instance.rs`) is served where the release has all that its digest leads
to, its language, its format of values, its hashes and the rows of its units are known here, its
proofs are carried by a line, and its programs may ask nothing but a hash and a sample. All that
`erat` asks stands [in a table](#what-a-theorem-asks-of-an-instance-and-what-erat-asks) beside what
a theorem asks.

The digest of an instance fixes its record. What a record names by a number is known here and is not
in it. The number of the language stands for the meaning of code, for the rule by which an operation
becomes the input of a hash and for the function of each name of a hash, and the number of the
formats for the format of values. An instance with another number is refused.

`show` says what the record of an instance has, the type of a claim, and the theorems that the
release names for the instance. Of a kind of messages it tells the key alone and says so. Of a type
it tells the first 64 types inside it, and of a type of sequences the first eight items. The purpose
of the line, the number of the coins and the arguments of the units are what the record says. The
verifier hashes the purpose that its code holds, and the programs are run with what the units
declare. The command compares neither with the record, which the text says beside the purpose and
beside the coins.

A claim and a witness are the format of a value of their types, at the naturals of the instance. A
proof is its bytes alone. A program of the instance runs with the tag of a run
(`Quod.Datum.runTag`), which stands in what is hashed for each coin. So the tag binds a proof to the
instance where the verdict rests on a coin. Where it rests on none, as at a true claim of the
repeated round, the verifier of another instance may accept the same proof.

Within its limit, `verify` gives the verdict that the instance has in Lean
(`Quod.Datum.Instance.verdict`). That is compared on cases and not proved. Lean has none where it
does not close the deployment, where this does not carry the verifier, and where its check does not
take the verifier. There the command may give one.

`prove` asks for the digest of the prover, since a prover is given the witness. It draws samples
from the operating system, and gives out a proof only where the verifier has accepted it. The proof
is written to a new file beside its path, `erat-N.part`, which is given its name at the path only
when it is whole. So nothing but a whole proof ever stands there, wherever the command is stopped;
the part beside it may be left then. Where `prove` fails it leaves no proof at the path, also where
it only fails to say that there is one. Where something is at the path, or its folder takes no new
file or no second name of one, `prove` fails before the prover runs, and leaves what is there as it
is. Only a regular file, or a link to one, is read, since another may have no end.

The limit of a run is 1 MiB where `--limit` gives none, and a file of a claim, a witness or a proof
has no more bytes. The instance is opened within it: it is asked of its naturals, of the arguments
of the units that it is deployed with, and of each size in the types of what its verifier and a
prover take and give, but for the type of an item of a sequence. A size in such a type, or in the
body of a program, is computed where a run needs it, and the limit is asked of it there. It is not
asked of the number of the coins, with which nothing here computes. `show` and `check` open an
instance within 1 MiB.

`verify` and `prove` run no code but what a digest of their words leads to, and do not know whether
one was published. So how long it takes to open an instance and to run it, and how much memory,
rests on the digest that is given, as what an accepted proof says does. The limit is of each natural
that an instance has, and not of how many it has: to open a record of 15 MiB that has a natural for
each byte takes 1.5 GiB of memory. A record has no more than 16 MiB.

A change of the canonical bytes in `Quod.Codec` is made in the table of `erat-code` too, and one
of the meaning, of a function of the core or of a unit in `erat-run`; the cases are written again
with it (`just cases`).

### Programs written by hand

`erat/by-hand` has the prover and the verifier of five schemes as a person writes them, from the
texts and from [the page on the bytes of a proof](proof-bytes.md): the equality of two logarithms,
the repeated round, sum-check of a table, and two that call it, the tree of products and the outputs
of a circuit. It takes no code from the other crates of the workspace, so it shows what it costs
that `erat` runs a program from its bytes.

`just measure-native` times the two sides in one process (`tool/benches/times.rs`). It prints two
tables with a row for each instance. The first one is in microseconds: the equality of two
logarithms and the repeated round as they are released, and the latter at 64, 1,024 and 4,096
rounds, whose records it makes, so no theorem names them. The second one is in milliseconds, since a
claim there grows as two to a number: sum-check of a table with two columns and the tree of
products, at 10 to 20 variables, and four layers of a circuit, at widths 3 to 7. The recipe makes
these claims, and the records but those of the circuits: a circuit has other programs at each width,
so Lean writes these instances (`erat/cases/timed/`). It takes a quarter of an hour.

- *Opened* is what `erat` takes to read the items of the release and to open the instance, once for
  any number of proofs.
- *Proved* is from a claim and a witness to a proof, which neither side verifies. The command
  `erat prove` verifies its proof too.
- *Verified* is from a claim and a proof to the verdict.
- *More a round* is what `erat` takes more than the program by hand for a verdict, over the number
  of rounds.
- *In words* is the program by hand with another arithmetic. It has five words of the processor for
  an element of the field, and its products and sums are those of the crate `fiat-crypto`, which are
  for this one modulus. *By hand* has naturals of any size there, as `erat` has, so beside it the
  interpreter is seen alone, and *In words* shows what the arithmetic takes.

Both sides take their numbers from `num-bigint` and their hash from `sha2`, and in one process they
run one copy of that code. A verdict on two logarithms has ten powers in a group of 4,096 bits and
little beside them. A round of the repeated round is a message, a coin and a comparison, so there
the time is the interpreter's. Neither side hashes a full piece of the line twice.

How long the powers take rests on where their code stands in memory, by a quarter and more. So the
recipe builds each function at a multiple of 64 bytes, and the tables of two commits can be
compared. The build of `cargo build --release` is another one. Nor do the tables say how fast a
program can be: these are written plainly, and compute the values that the text does, each once and
some by a shorter formula. Two steps of a circuit they leave out.

One is at the gates. A gate has a kind and two places, and all of these are elements of the field.
Where they are zeros and ones the program by hand looks the gate up at its row of the table, and
where they are not it goes through all rows, as the text does for every gate. So a circuit has two
rows at a width: with gates of any elements both sides go through all rows, and with gates of zeros
and ones the table shows what such a lookup saves. The other is at the outputs, which are in the
claim: the prover of the text computes them from the layer below and does not use them.

`just measure-lean` times the verdict that an instance has in Lean, which `just path` compares with
that of `erat`. Its table has sum-check of a table and the tree of products, at 10, 12 and 14
variables, in seconds. The claims are made for it, so they are not those of the other table, and
`erat` makes the proofs. Lean interprets the code of this project, so a verdict takes more than a
thousand times as long as with `erat`. With one variable more it takes more than twice as long, and
the tree of products at 15 variables is beyond the 600 seconds for which `just path` waits. The
recipe takes some twelve minutes where the schemes are built.

No theorem is about a program by hand. Its tests (`tool/tests/by_hand.rs`) ask for the verdict of
Lean on each claim and proof that the cases have at its instances, and that it and `erat` take the
proofs of each other. In a proof of sum-check they write each element in turn as a number that is
not below the modulus, which `erat` and each program by hand are to refuse. Among the mistakes that
`just test-native` seeds are checks that such a program leaves out, since one that asks less would
be faster. The tests also run the program that measures, for one turn and with no table.

### What a theorem asks of an instance, and what `erat` asks

Whoever makes the record of an instance makes the release too. So nothing that `erat` asks of the
two shows that an accepted proof says something: a verifier may accept everything. A theorem at the
digest shows it, and it asks more of the instance than `erat` does. `erat` refuses what it would run
otherwise than Lean means it, what it cannot run, and what the release answers with no second copy
of a definition of Lean. What is left is the theorem's: an instance of which it is not so is served,
and no theorem is about it.

| A theorem asks (`Quod.Datum.Instance.RunsAt`) | `erat` asks | Served, and no theorem is about it |
|---|---|---|
| that the numbers of the language and of the format of values are those that are known, and that a line carries the proof | the same | nothing |
| that the uses of units are in the order of their keys, each with a pin, and that no unit declares a kind of messages | the same | nothing |
| that the hash of a use is known and answers every operation of its unit (`Demonstrandum.HashRule.answerAll`) | the same | nothing |
| that the library has the unit of a use, for the part in which it stands, at these arguments, and with the meaning that its pin names | the same of a unit that declares a function or a primitive type, which has a row here; nothing of another | a unit that the library has not, one that is for another part, the commitment in the clear with an argument, and one whose pin names another meaning |
| that a pin names what the unit declares at its key, its arguments and the number of the coins | that the release has what the pin names, since the programs are run with that | pins for another number of coins, and a unit that declares what another one does |
| that what the units declare is a vocabulary together with the kinds of the commitments (`Quod.Datum.UnitData.together`), and that the catalogue gives it a model | that none declares a name of the core and no two declare one name, and that each declares in the same words what another is written over | a kind that is read by a function which no unit declares, that gives this function other static arguments than it takes, or one more, that has other types than it takes and gives there, that has a type which nothing declares or one that is not well formed over its own numbers and types, whose answer has no value, or that holds a handle |
| that the deployment carries the verifier (`Demonstrandum.Catalogue.carries`): that it is what the line makes of some programs, with the purpose, the format and the checks of the commitments that the record names | nothing; `show` says beside the purpose that it is not compared with what the verifier hashes | each other verifier, one that accepts everything among them |
| that the programs are code which Lean's check takes (`Quod.Datum.Resolved.checked`) | how many naturals they take, and that the units declare alike each type, function and operation that they say they use, and a commitment holds each kind that they say in the same words | a program with a value of a wrong type |
| that a program may ask nothing but what the model answers, and nothing of an interaction (`Quod.Datum.Resolved.alone`) | the same of code that the check takes, when an instance or a prover is opened | nothing |
| that the verifier takes a tag, a claim and a proof and gives the empty tuple, and that a prover takes a tag, a claim and a witness and gives a proof | the same | nothing |
| that each run of the verifier ends with an acceptance or a rejection (`Demonstrandum.Model.total`) | nothing; a run that ends otherwise gives no verdict | a verifier that stops at some proof |
| what a claim says, and how often a false one is accepted at the most | nothing | each instance that no theorem of soundness names |

Seventeen of the deployments of [the cases](#tests-of-the-native-side) are served and not closed by
Lean. `erat/tool/tests/closing.rs` names them, each with what it shows, and asks that no other is.
`erat` also refuses what a theorem may be about:

| Refused | When |
|---|---|
| a release that has not all the items, or that is above its size | the instance is opened |
| a unit that declares a function or a primitive type and has no row here, and one that takes a hash and declares no operation; none of the library's is such a unit | the instance is opened |
| a primitive type that has no natural below its size, one whose bytes do not hold each that is, or more bytes than a `usize` counts | the instance is opened |
| a program that may ask a query of a kind which no package in it answers | the instance or the prover is opened |
| a verifier that draws a sample | it draws one |
| what is above the limit of a run, and what stands in each other deeper than 128 levels | the instance is opened, or it is read or run |

**What to ask of Lean.** Whether a theorem is about an instance, and what it says of an accepted
proof, is read in its statement, with the digest that `verify` is given. The name of a theorem of [a
release](#releases) begins with the module to import, which ends at `Published` or at `Released`:

```lean
import QuodSchemes.EqualRatioLine.Published

#check (QuodSchemes.EqualRatioLine.Published.sound_p25519 :
  Demonstrandum.Sound QuodLibrary.catalogue 0x… _ _ _ _ _)
#print axioms QuodSchemes.EqualRatioLine.Published.sound_p25519
```

The first is an error where the theorem is at another digest, and the second is to name `propext`,
`Classical.choice` and `Quot.sound` alone. Of an instance that no theorem names, Lean says whether
one may: `Quod.Datum.InstanceRecord.read` gives the record from the item of the instance, after its
first two bytes, and `record.deployment.closed QuodLibrary.catalogue.records` is true where the
library closes the deployment. `Quod.Datum.Instance.wellFormed QuodLibrary.catalogue` asks this, the
hashes and the purpose of an instance with its verifier in hand. Neither says what an accepted proof
is worth. `just path` has Lean close a deployment before it runs `erat`.

**What to ask of the claim.** A verdict is of the claim that is given, and a theorem of soundness
bounds how often a false one is accepted. Neither says that it is the claim which somebody means. At
the equality of two logarithms all four elements stand in the claim, and of any two elements `g` and
`h` the claim `(g, h, g, h)` is true, with the witness 1. So whoever asks for a verdict makes the
claim from what they know, or compares each part of it with that.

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
| `just cases` | builds the module that writes the cases of the native side, puts what it writes in `erat/cases/` in the place of the files there, with the examples of [the releases](#releases) in their folders, and writes the index of all of them. It builds the schemes and no module that pins the digest of a program or of an instance |
| `just data` | builds what reads a text and writes [the module of data](language.md#the-data-of-a-text) beside each text again, and beside the texts of a list the modules of [their rules](language.md#the-rules-of-a-text). It builds none of these modules, so it runs where one is damaged. A module that it changes was not the one of its text |
| `just releases` | builds the module that writes the theorems of [the releases](#releases) and what their digests lead to, writes both to `releases/` and checks the releases, their examples too. It builds the schemes |
| `just path FILE SCHEME NATURALS CLAIM WITNESS [SECONDS]` | takes a scheme of a text [to a verdict of the native verifier and its theorems](language.md#from-a-text-to-a-verdict-and-its-theorems). It builds the schemes and the command of `erat/` |
| `just instance FILE SCHEME NATURALS FOLDER [SECONDS]` | writes what the command of `erat/` reads of a scheme of a text at static naturals to a new folder, and says [its theorems](language.md#from-a-text-to-a-verdict-and-its-theorems) as `just path` does. It runs nothing, and builds the schemes |
| `just test-path` | runs `just path` on the five texts of the library whose schemes are deployed over a line and on others, with claims in files, with a verifier that Lean is not done with, with native tools that are not `erat`, with programs that fail and with the signals that end a program, and compares the code of each exit and what is said, and that no file is left. It runs `just instance` too, and `erat` on a folder that this writes. It builds the same |
| `just test-faults [PART ...]` | makes each [known fault](#known-faults) in a copy of the file that has it, and asks that the check that is to refuse it does. With parts of names it tries those faults alone. Build the libraries first, since a check of a text or of a module of Lean builds what it needs of them |
| `just measure-native [TURNS]` | times what `erat/` runs beside [the programs written by hand](#programs-written-by-hand), in 15 turns where none are given, and prints two tables. It sets no bound on a time and changes no file |
| `just measure-lean` | times [verdicts in Lean](#programs-written-by-hand) at claims of three sizes, and prints a table. It builds the schemes and the command of `erat/`, sets no bound on a time and changes no file |
| `just count-lines` | counts [the lines that each published theorem rests on](#the-lines-under-a-published-theorem) in the folders of the schemes, and prints them beside the lines of the texts. It builds the schemes and changes no file |
| `just count-lines-to-read` | counts [the lines that the statement of each published theorem leads to](#the-lines-to-read-for-a-published-theorem), an upper bound on the declarations to read to know what it says. It builds the schemes and changes no file |
| `just check` | runs the public tree guard, checks document links, fragments and reachability, checks tracked and trackable Lean sources for logging commands, for the 1,000-line limit, which does not hold of the modules that `just data` writes, and for a public name that two modules declare, compares holes with [the list](holes.md), checks for unlisted compile-time code in libraries, runs the import and package checks of `just check-layers` and the hashes of `just check-digests`, compares the Lean definitions that the native cases rest on, and the cases, with [their index](#tests-of-the-native-side), asks that the programs of the schemes are among the cases with the digests that are pinned and that a case has each digest that a scheme publishes, compares the SHA-256 of each text with the one in the module of its data, asks that a test compares the two, asks for a theorem [of one form](language.md#what-a-text-says), in which the code means what the text says, and runs the rules for [the bytes of a proof](proof-bytes.md) on the examples of [the releases](#releases) and of the cases. These are source checks. The kernel checks the proofs |
| `just check-layers` | checks the import layers, private openings, transitive dependencies of the generic goal and the approved equal-ratio statement, what the published statements import in public, independence of the two proofs, imports and target roots of the axiom audits, and membership of all modules in the package's default targets |
| `just check-digests` | computes the digests that the theorems of [the releases](#releases) name again with Python's `hashlib`: through the sequences of bytes in the `items.txt` of a release, each record, each part and each node that a node names. An item missing, changed or left over is refused, and so are releases whose theorems are not those that the audit reports |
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
   instances. Put them there. Where the scheme is published, as `RepeatedRound` is, put them with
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

## Releases

A release has the programs and the instances of what the schemes of a text publish, as data for
whoever runs them outside Lean. The command `erat` [reads it](#the-native-side), shows its
instances, and makes and verifies proofs at them. It is a folder of `releases/`, by the name of the
folder that the text has in `QuodSchemes`, with three files:

- `theorems.txt` has a line for each published theorem, `sound NAME INSTANCE` or
  `complete NAME INSTANCE PROVER`, with the digests that its statement names, in the order of the
  names. A name has the visible characters of ASCII and begins with that of the theorem's module,
  which ends at `Published` or at `Released`;
- `items.txt` has every sequence of bytes that those digests lead to, each once, one on a line, in
  lower-case hexadecimal: the record of each instance, what each unit of its deployment declares,
  and the nodes, definitions and packages of its verifier and of the prover. They stand in the order
  in which the theorems lead to them: a record, what its units declare in the order of its pins, and
  its verifier, and of each part its definition or package, its node, and then what fills it;
- `examples.txt` has proofs at the instances that the theorems name, each with its verdict, with
  what the hash of the line is asked at and with the coins that are read, for whoever
  [writes a verifier of their own](proof-bytes.md#the-examples-of-a-release).

Lean writes all three. `just releases` writes the first two from the published theorems. `just
cases` writes the examples, which are among the [cases of the native
side](#tests-of-the-native-side) and rest on no published theorem, and makes the folder of a release
that has none. So for a new release run `just cases`, and then `just releases`. No command takes a
folder away.

**At another size.** A statement in a release names the digest of an instance, and so it is about
one size. What is published of the text of sum-check [holds at every
size](language.md#the-rules-of-a-text) at which the record makes an instance and the numbers of the
goal cover its protocol, and the release has each of its four schemes at one size: a table of eight
rows, eight values, one layer of two gates at a point, and two layers of two gates. The statement at
the digest of another size follows as these do in
[`QuodSchemes.SumCheck.Released`](../schemes/QuodSchemes/SumCheck/Released.lean), with the static
naturals of that size and with the two digests that
[`just instance`](language.md#from-a-text-to-a-verdict-and-its-theorems) says there. The kernel
computes the digests again. The folder that `just instance` writes is a release for `erat prove` and
`erat verify`, but for the line of the theorem.

None of the files is trusted. Whoever holds a digest from a theorem takes the item that hashes to
it, finds in the record of the instance the deployment, the naturals and the digests of what the
units declare and of the verifier, and goes on from there. What a unit means is in no item. The
record has a digest of it, and who computes the functions of the unit compares it with that of the
meaning that they are written for. No digest covers the examples: they are a test, and no part of
what a theorem says.

**When a release is given out.** The folders of `releases/` are of the tree that they stand in. They
are written again where a program, a unit or the language changes, so a revision of this repository
has the releases that fit its theorems and its command `erat`. A release that is given out apart
from its revision may be read beside another one. The first that is fixes what its numbers stand
for: the version of each unit that it names, and the number of the language. None is given out.

**What the digests do not hold.** The number of the language stands for the declarations of `Quod`
and `Demonstrandum` that give code its meaning, a published statement its content and an instance
its verdict, and the pin of a unit for those of the unit. None of them sees the version of Lean, the
two requirements, or what runs the code outside Lean. And a theorem is one at the library's
catalogue. Another catalogue with the same records and other meanings, such as one whose transport
makes other verifiers, has the same instances with the same digests, and a theorem there says
something else. So whoever relies on a theorem reads it and builds it at a revision of this
repository; a release says which programs it is about.

`QuodSchemesTests.Support.Releases` names the releases, each by the records of the schemes of one
text that are released, with the static naturals of every instance. The rest is computed
(`QuodSchemesTests.Support.ReleaseFiles`): `Quod.Datum.Scheme.made` (`QuodSchemes.Record`) gives the
instance of a record at naturals and its prover, at the library's catalogue and with the library's
list of what makes provers, and closes the deployment at the widest block of coins that the verifier
draws. The theorems are those of the schemes (`#published_theorems`): every theorem whose statement
is `Sound` or `Complete`, whatever its name is. The command that lists them refuses one at another
catalogue than the library's, with a digest that is no numeral, over an axiom beside the three, or
with a name that a line of the release cannot carry. It refuses as well what has one of the two
forms in its type and is no theorem of it, as a statement with a premise, or one that names a form
through a definition or a structure. And it refuses a statement over a definition whose body it does
not see, whatever else it says, since that body may name a form: what a scheme's theorem names
stands in an exposed section.

**What a release does not say.** The theorems that it lists are published. That no other theorem
speaks of the instance is not said. A theorem that names neither form, over bodies that are all
seen, is neither listed nor refused: one about an instance in hand (`Instance.Sound`), which a
scheme proves before it publishes, and one that writes out what a form says. Nor is what a module
keeps to itself, such as a private theorem, which no other module can name.

What ties a release to the theorems, in this order:

1. the kernel checks each theorem, which names its instance by digest;
2. `QuodSchemesTests.Axioms` reports the theorems with their digests, so a build with another list
   fails;
3. `just check-digests` compares the releases with that report, and computes each digest again from
   the items;
4. `just test-native` checks each release with the command: it is whole, and has a theorem of
   soundness of each instance. With its items, proofs of its examples are made and verified as in
   Lean, one that is accepted for each prover that a theorem names, and each example is given its
   verdict, as is each other pair of a claim and a proof that the [native
   cases](#tests-of-the-native-side) have at its instances.

`just releases` fails where the instance of a released scheme is named by no published theorem,
where a theorem names another prover than the generated one, and where a published theorem of the
schemes that the module of the releases imports is in no release. The check says that of every
theorem in the audit's report. It refuses a release with no theorem, and a theorem in the folder of
another scheme.

A released scheme is over a line, and the purpose of the line is that of one scheme. The module of
the releases does not build where a scheme is over none, where two are at one purpose, where one has
no list of naturals or a list twice, where a release has no scheme, and where two releases have one
name. A line starts from its purpose, and the tag follows. In a run the tag is a digest of the
digest of the instance, and tells the lines of two schemes at one purpose apart. In the games the
player chooses it, so the theorems speak of lines at every tag, and there the purpose alone keeps
the lines of two schemes apart. What is chosen of a deployment stands in the text, so a protocol at
another slot or at another modulus is another text: it has a purpose of its own and is a release of
its own. Its theorems stand in a namespace of their own too, since the check takes the folder of a
theorem from the name after `QuodSchemes`.

The [index of the native cases](#tests-of-the-native-side) ties `examples.txt` to Lean. `just check`
refuses an example that is changed or left out, and one that was written by a definition with
another text. After a change of such a definition run `just cases`. `just check` builds no Lean, so
it need not find an example that is changed or left out by hand in the release and in the index
alike. It finds one where [the rules for the bytes of a proof](proof-bytes.md), which it runs on
every example, give something else.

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

`just cases` writes what the definitions of Lean do (`QuodSchemesTests.Support.WriteNativeCases`),
and the tests in `erat/` compare the crates with it. `erat/cases/` holds a file of text for each
kind of case, with bytes in hexadecimal, and the folder of each [release](#releases) its examples:

| File | Holds | Compared |
|---|---|---|
| `tree.txt` | programs: ten small ones that together hold every form of the language, each list of a node with several items, and lengths of two digits (`QuodTests.Codec.Forms`); and those of the schemes, of each scheme the verifier and the prover whose digests its tests pin | the bytes written back, the words of the tree, and the digest of the program |
| `read.txt` | copies of the programs with a byte changed or left out, or cut | the tree that is read, by the front of the SHA-256 of its words and of its digest, or the refusal with its reason |
| `forms.txt` | each constructor and structure of the data and of a node, with the names of its parts | the tables of `erat-code` |
| `runs.txt` | runs of each function of the core at the edges of its domain, of each form of the language, of forms in one another, and of packages with their handles | the end of the run with its result, and each operation asked, with its static values and its arguments |
| `hashes.txt` | operations that a hash computes, at types and lengths of many shapes, types that hold a handle among them, under tags of up to 300 bytes, and the functions of the unit `transport` | the same, with the input of the hash and what it gives |
| `names.txt` | the names of the functions of a hash that are known, each with the greatest number of bytes that it gives | the names and the numbers in `HASHES` |
| `outputs.txt` | what each of these functions gives of an input of 65,537 bytes, and outputs of 257 and of 65,537 hashes of an input of three, each by the front of its SHA-256 | what the function of that name in `HASHES` gives |
| `answers.txt` | declarations of operations, with each form of a type as an argument and as the reply, and whether each shows that the function that is known answers the operation wherever it is asked | whether it shows that of the hash in `HASHES` |
| `fields.txt` | modulo six primes, the largest of 521 bits, and modulo nine other numbers, from 1 to one of 4,096 bits, the functions of the unit `arithmetic`, and the equality, the formats, the coins and the samples of what holds an element; and the prover and the verifier of equal ratio over the line at two of the primes, as in `schemes.txt`, but for the proof at the larger one, of which one byte in nine is changed | the same |
| `groups.txt` | over the residues modulo 23 with the order 11, over the group of an election system, of 4,096 bits, and at six edges of the numbers, among them an order above the modulus, an even modulus of more than one word and an order longer than the modulus: the functions of the unit `prime_group`, the equality of elements, and the formats of elements and scalars at values, at bytes of no value and at bytes too few or too many; and the prover and the verifier of the equality of two logarithms over the line at the first two of the groups, as in `schemes.txt`, but for the proof at the longer one, of which one byte in 210 is changed | the same |
| `digests.txt` | at digests of 1, 2, 32 and 33 bytes: the two functions of the units `tree` and `flat` between a digest and its bytes, each alone and after the other, the equality of digests, and their format at digests, at bytes with more after them, at bytes too few and at none; and that no coin gives a digest | the same |
| `schemes.txt` | the provers and the verifiers of the repeated round and of the opened entry: honest runs, each proof with bytes changed (each byte, and of the opened entry each byte of the first proof and one in nine of the others), cut and made longer, and at another claim and another input of the run | the same |
| `units.txt` | the units of the library, each with its version, its part and the digest of its meaning | the rows of `erat_run::LIBRARY`: one for each unit that declares a function or a primitive type where a run uses it, and no other |
| `deployments.txt` | records of deployments, closed ones and others, among them one with each commitment of the library to the kind of the opened entry and one with commitments to two kinds, with the words of each, and whether the functions that it names answer all that its units declare | the bytes written back, the words, and whether the deployment is served |
| `declarations.txt` | what the units of these deployments declare, as a release holds it, for each pin that is the digest of something | that a deployment is served where Lean closes it and the functions that it names answer, and beside [those that are served and not closed](#what-a-theorem-asks-of-an-instance-and-what-erat-asks) alone |
| `interfaces.txt` | programs by what each may ask, at a deployment of the cases that has no kind of messages and at one that has a kind: each operation of the model and of an interaction, named in the interface of the program or filling one of its parameters; with each whether the check takes it, whether the model answers all that it may ask, whether it may ask nothing of an interaction, and whether the deployment carries it as its verifier | of those that the check takes, that an instance with the program is opened where the model answers and nothing is of an interaction, but for a query of a kind, and nowhere else; and that a verifier which accepts everything is run, of which all is so but that it is carried |
| `release/` | a release of instances that are tried and that the [releases](#releases) do not have: two of the repeated round, one of sum-check of a table with three columns, three of a circuit by its outputs, one of these with no layer and one with layers of a single gate, and one of each of two schemes of the tests, one whose coins are drawn in blocks of one, three and one, and one whose proof ends with three openings of commitments of two units | what its digests lead to, whole |
| `timed/` | the instances of a circuit that [`just measure-native`](#programs-written-by-hand) times, with what is not in `release/` of what their digests lead to | at the least of the widths, that the two sides take the proofs of each other |
| `examples.txt` of `release/` and of each release | the [examples](proof-bytes.md#the-examples-of-a-release) at each instance that is tried, which are those of the releases and of `release/` | the tag, and each verdict; where there is none, the refusal of the claim |
| `instances.txt` | the examples whose proof is that of Lean's prover, true claims and false ones, each by its instance and its name, with the prover, a witness and whether the prover samples | what the command `erat` says of the proof, and the proof that it makes, which is another where the prover samples |
| `verdicts.txt` | other strings of bytes given as a claim and as a proof at the same instances, each pair with the verdict of the instance (`Quod.Datum.Instance.verdict`) or with none: claims with the proofs of others, strings that are no proof, and strings that are no claim | the verdict; where there is none, the refusal of the claim |

The words of a tree are the names of its constructors and fields and what they hold, in the text
that Lean derives from the definitions (`QuodTests.Codec.Words`). A reader that takes one tag
for another of the same shape writes every program back as it was; its words are others.
`forms.txt` and the words hold the records of a deployment and of an instance too.

A case of a run (`QuodSchemesTests.Support.RunCases`) holds all that the run is given: the bytes of
the program with its digest, the units of its deployment with what each declares, the kinds that
stand beside them, the naturals, the arguments and the answer to each operation. The programs are
code that the check accepts, but for some of `runs.txt` that show how a handle is found. No case
ends in a fault, where the two sides are not to agree. A run that the interpreter refuses at its
limits has no case either, since Lean's meaning has no limits. Tests of the crate ask for each
refusal; that a run of some code which the check refuses ends in a fault where its types do not
hold; that programs which make a longer value, by a function, by a form of the language, by a size
or at a primitive type, are refused at a limit of one less than they need, and at no higher one;
that a string which a hash is asked at is not copied for it, nor a line for a message behind it;
that a string says the same whatever is put behind it; that every case of `runs.txt`,
`hashes.txt` and `fields.txt` ends as in Lean or is refused at each of 23 limits, from none to a
mebibyte; and that the deepest run computes with the deepest code within three quarters of the stack
that is said to hold it.

What a hash gives is compared with Lean at each question of a run, from a world that keeps what it
was asked before. Other tests of `erat` ask a world a list of questions in which each comes after
each other one, and compare what it answers with what a new world does. They also count the bytes
that a hash goes through as a line goes on.

What a prover samples is told in a case, since no hash gives it. Other tests of `erat` draw samples
from a source that gives each string of a length once, and ask that each value comes as often as
each other one; ask that no limit refuses one value of a type and gives another; and prove equal
ratio with the random bytes of the operating system.

A case of the command (`QuodSchemesTests.Support.ReleaseCases`) stands in files, and the tests run
`erat` on them as a program of its own. They ask that a proof is made and verified with the verdict
that Lean has, that each way to end has its code, and that a file or a word of the command that is
wrong in one place is refused. Other tests run it on small verifiers that are written for them: they
ask that each byte of a file counts, that a file above its limit or with no end is not read, that an
instance is opened within the limit of its runs, that a file that is there is not written over, that
a part of a proof never stands at its path, and that what is not said is not done. Where the system
is to fail in one of them, as where it gives no random bytes or does not keep a file, a function
that `cc` builds is loaded in the place of the system's; these tests are on Linux alone. Tests of
the crate make other releases and deployments, part by part, and ask for each refusal.

Other tests of `erat-code` ask that bytes that Lean gave no answer for are answered with no panic,
that nesting is refused beyond the limit within the stack of a thread, that a length that the
bytes claim allocates nothing, and that a refusal is printed in a line.

`scripts/check_native_tests.py` seeds the mistakes of `scripts/native_mistakes.py` and
`scripts/native_tool_mistakes.py` in copies of the workspace, one in each, and asks that a test
fails on each copy. With `--every` it also exchanges each two neighbouring tags of every table and
each two neighbouring parts of one type. With parts of names, of sources or of mistakes, it tries
those alone. A copy holds the workspace, and the [releases](#releases) stand beside it as they do
beside the workspace.

The first run in a tree looks for each mistake with the whole lists of tests for its source, one
after the other until a test fails. It keeps which test that was in the target directory of Cargo.
The next run tries that test first, alone, and the lists where it does not fail. So each run reports
a mistake that no test finds, and those after the first take less time.

The cases are right for the definitions that wrote them. `erat/cases/sources.txt` holds a digest of
the definitions of each module that they rest on, without its theorems and comments, and one of each
file of the package: the version of Lean, from which it derives the words, its options, and the
versions of the libraries from elsewhere. It also holds the digest that `QuodSchemesTests.Axioms`
pins beside the number of the language, which is of every declaration that the verdict of an
instance goes through. `just check` and `just test-native` refuse a change of one until `just cases`
has written the cases again (`scripts/check_native_cases.py`). They also refuse a file of cases that
is changed, left out or added by hand: the index has a digest of each file, and nothing writes it
but `just cases`, which puts Lean's files in the place of those that are there. An index that is
computed by hand to fit such a file passes, since neither builds Lean. Then the tests find a case
that says something else than the crates do, but not every case that is left out. `just cases` finds
both.

Lean says which modules these are, and no list is kept by hand. The command that writes the cases
goes through the terms that it is made of, and writes the module of each definition that it finds
there (`QuodSchemesTests.Support.Sources`). Where Lean compiles a function as another one, it goes
through that one as well, and it refuses a function of this package with no term that says what it
computes. So no definition that a case is computed with is left out when the cases are written. The
test `QuodSchemesTests.Support.Sources.Compiled` asks that the list has the module of each function
that the compiled code of the command calls. A macro and a coercion leave no name in a term, so the
modules that Lean recorded as used where it made these terms are taken too. The record is of more
than these, so some modules are there in vain.

The index is of texts and not of terms. Lean may make another term of a text that is as it was,
since it reads the text with things of other modules that the term need not name. For example:

- an instance, a notation or a name that an imported module has more or fewer, or another priority
  of an instance;
- an import more or fewer;
- a type or a pattern that Lean unfolds, a notation that a coercion is written with, or code that
  makes a term, where one of them has changed.

`just check` tells such a change only where it changes a definition in a module of the list, and the
new term may name a definition of a module that is not there. `just cases` writes what Lean makes
then, and it changes no file where the cases are right, so run it on a change before it lands. Of
the declarations that a verdict goes through, the build of `QuodSchemesTests.Axioms` tells a term
that is another, since the digest that it pins is of their terms.

The last line of the index is the digest of the others. So two branches that each wrote the cases do
not merge without a conflict there, since no tree had the definitions of both when the cases were
written. `just cases` on the merged tree resolves it, and writes over what a conflict leaves in the
files of cases.

The same check compares the digests of the programs in `tree.txt` with those that the tests of each
scheme pin, and refuses a scheme whose verifier or prover is not there or has another digest. A test
of `erat` makes a release of each program in `tree.txt` with a digest for each item, and asks that
the digest that Lean gives leads to the program in it.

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
programs, nor the check of the [releases](#releases), nor the rules for [the bytes of a
proof](proof-bytes.md), nor the index of the native cases, nor the comparison of the texts with
their data, which `just check` runs locally. It runs on a self-hosted runner for a pull request into
`main` or `next` and for a push to either, builds nothing and runs no native test. Run the affected
libraries and tests locally, `just check` for every change, and `just test-native` for a change of
the canonical bytes, of the meaning of code, of a unit's functions or of `erat/`. A change to shared
semantics should include all four test suites and, when the sandbox is available and the hole list
is empty, `just check-sandbox`. Report the checks and any missing validation in the pull request.
The build audits recorded axioms. The sandbox check also replays declarations through the kernel.
