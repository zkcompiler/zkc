# Architecture

One page: what the libraries are for, how they are layered, where each component lives and
what of it is proved. The [development guide](development.md) says what each folder holds, and
`just modules` lists every module; the [list of holes](holes.md) says which declared bodies are
open.

## What is built

An author writes a protocol once, for all its roles, as a description. From the description
come the programs that run, a verifier and a prover, and statements about those programs at the
level of bytes: soundness, knowledge and completeness, each a bound in a game whose idealized
primitives are named. A statement is proved with the three axioms of the
[contribution guide](../.github/CONTRIBUTING.md#change-requirements) and no other.

A statement is about code, and its proof is about an interaction of the theory, which has no
code. Between them stands one kind of theorem: this code behaves as that interaction does. It
is proved once for the code that every description generates, and once for each component
that is written by hand in a library.

## The four libraries

| Library | Holds | Imports |
|---|---|---|
| [`Quod`](../quod/Quod) | the data of the compiler: code, descriptions, canonical bytes, digests; the frontend, which turns a text into code and descriptions; and the printer, which writes these as Lean source | nothing of the others |
| [`Demonstrandum`](../demonstrandum/Demonstrandum) | what is proved for every protocol: the meaning of code, the statements, the theory, and what joins code to the theory | `Quod` |
| [`QuodLibrary`](../library/QuodLibrary) | the units: components written in code, each with its meaning and its law | the two above |
| [`QuodSchemes`](../schemes/QuodSchemes) | the schemes: a protocol with its deployment, its statement and the proofs of its goals | the three above |

Each has its tests beside it. Which folder may import which is a table in `scripts/layers.py`,
checked by `just check`: a module takes the layer of its folder, and an import outside the table is
refused. `QuodSchemes.Record` is a layer of its own: what holds of the scheme of every record
imports the units, the bridges and what is published, and no scheme; a scheme imports it.

Beside them stands `erat`, a Cargo workspace with no Lean in it. It reads and writes the canonical
bytes of code in hand (`erat-code`), runs them (`erat-run`), computes what the hash of a deployment
answers, and proves and verifies at an instance with files (`erat`). Nothing of it is proved: it is
a second implementation, and [its tests](native-side.md#tests-of-the-native-side) compare it with
Lean's on cases that Lean writes.

## The layers of `Demonstrandum`

| Folder | Question it answers |
|---|---|
| `Semantics` | what does code mean when it runs? |
| `Text` | what does a text say, apart from what the frontend makes of it? |
| `Statement` | what does a goal state: which game, over which programs, in which world? |
| `Theory` | what is an interaction, and what bounds its games? No code. |
| `Source` | does the code generated from a description do what the description says? |
| `Bridge` | does a program in a world behave as an interaction of the theory does? |
| `Publication` | what do the statement of a goal and the run of its game say of an instance that a digest names? |

A reader who wants to know what a theorem says reads `Statement`, the data in `Quod` and the
definitions of meaning under `Semantics/Spec`. The module `Turns` there gives nothing a meaning, nor
do the two functions of `Eval` whose names end with `Compiled`: compiled code goes through the
rounds of a loop and of a search by them, and theorems say that these are the rounds of the meaning.
A reader who wants to know whether the code of a scheme means what its text says reads the text and
`Text`: a theorem of each text says so of its definitions, of its relations and of the programs of
its protocols ([what a text says](language.md#what-a-text-says)). One law for every text says that
the instance which the record of the text makes is made of these programs. Nothing under `Statement`
imports the theory or a bridge, and nothing there but `Statement/Rule` a law of the meaning, save
for a proof that a definition holds. Such an import is private and the module hides no body, so Lean
refuses whatever the module says with the law. `scripts/layers.py` lists the import, and the check
of the layers asks for both.

What a scheme publishes is read in the same way. Its module `Published` imports in public only what
its statements are said with: the statement that a goal is published
(`Statement/Published/Goal`), the data of the scheme, its relation, and what these import in public.
It imports its proofs in private. Lean refuses a statement, and a body that is shown, where it names
something of a private import. It takes a proof that does, and a body that is hidden: the audit of
the published theorems (`#published_theorems`) refuses a statement over a definition whose body is
not seen, and it needs a build.
`scripts/check_layers.py` needs none. It asks of each module of a scheme that is named `Published`
or lies under one that it imports in public nothing of the theory, of the sources, of the bridges,
of the laws of the meaning or of the passage to what is published. It lists the opened entry, which
is a scheme over an installation and whose module imports these in public: of its imports it does
not hold, and what its statements mention is not asked there.

Two modules under `Statement` are of a run and of no goal. `Statement/Rule` says at which bytes a
deployed program asks a hash and which value the reply is, and proves that no input of a hash begins
another and that each reply is given by one string of bytes. `Statement/Rule/Answer` says which
function the name of a hash stands for, and so what a use of a unit answers to an operation of the
unit. What is published of a scheme asks that the functions which its deployment names answer every
operation that its units declare.

`Bridge` is divided by what is joined:

| Folder | Content |
|---|---|
| `Bridge/World` | one operation through a model's world: services, ownership, the store of messages, a unit's function, coverage, that checked code cannot fault, and that it asks and takes only what is declared; and what the services hold after a run, with the runs in which they answer as a function |
| `Bridge/Program` | a program read as a hearing, a speaking or a decision of the theory, and a process with every end read as a rejection |
| `Bridge/Table` | the game at one random function: its search game, state restoration, completeness |
| `Bridge/Line` | the line: chunks of bytes, the address of a cell, the reader and the speaker of a line |
| `Bridge/Opening` | the game at a table of services, the line's hash and the hashes of the commitments, and the two handlers of the commitments, the one that checks and the one that commits |
| `Bridge/Goal` | the last steps: from a route of the theory to the statement of a goal |

## What is published of a scheme

A user of a verifier reads a theorem that names no scheme and no description:
[`Sound` or `Complete`](../demonstrandum/Demonstrandum/Statement/Published.lean) at the digest of an
instance, the type of a claim, the type of a witness, what the primitive types that these name stand
for, the relation between the two and the bound. An instance is a closed deployment, the naturals of
a run and the verifier's code, and its digest is SHA-256 of canonical bytes that name the code by
its own digest. The deployment names each unit that it uses with a pin: the digest of what the unit
declares, and the digest of its meaning.

What a deployment means, and which verifier it makes, are computed from its choices alone, its uses
of units and the kinds that its commitments hold, at a
[catalogue of units](../demonstrandum/Demonstrandum/Statement/Catalogue.lean). Each unit says what it
supplies at a use: its declarations with their functions, its hashes as random functions, the code
that a verifier has of it as a commitment to a kind, and, of a transport, the verifier that it makes
of the programs of a scheme at the commitments of the deployment
([`Catalogue/Verifier`](../demonstrandum/Demonstrandum/Statement/Catalogue/Verifier.lean)). What is
asked of a unit beside its record is proved once, where the unit is written (`PlacedUnit.Lawful`).
So what a theorem takes of the hashes and of the verifier of a deployment holds at every catalogue,
whichever units the deployment uses. Two deployments at one capacity, over one use of a transport,
that carry one verifier have the same purpose, the same format and the same checks of their
commitments (`Catalogue.carries_told`), and the classes under which the queries of a player are
counted are the names that closing keeps apart (`Catalogue.charges_of_assembly`). What its verifiers
do with the claim and the proof is not asked of a transport, since soundness is proved of each
instance. Nor is it asked that they hash the tag of a run, which no statement says.

Of a catalogue nothing matters to a deployment but the units that it names. What is said of an
instance at one catalogue holds at every other that has the same units under these names
([`Instance.Sound.at_units` and `Instance.Complete.at_units`](../demonstrandum/Demonstrandum/Statement/Published/Laws.lean)),
so whoever reads a statement of an instance may read it at these units alone. The instance has one
verdict there too, and a scheme one instance and one prover, where what makes provers beside the two
has the same for these units (`Instance.verdict_at_units`, `CheckedScheme.deployed_at_units`).

Of the primitive types of a deployment a statement says what those stand for that its claim or its
witness names. Of any other, such as the one in which a tree of hashes says a digest, it says
nothing: for one relation of the values of the two it holds whatever it gives this type
(`Instance.Sound.at_types`, `Instance.Complete.at_types`), and a relation that speaks of the type by
itself speaks of what the statement gives it.

What makes a prover stands beside a catalogue, in a list of its own
([`Catalogue/Prover`](../demonstrandum/Demonstrandum/Statement/Catalogue/Prover.lean)): for a version
of a transport, what the transport makes of the program that speaks, and the types of which it draws
a coin; for a version of a commitment, the programs that commit to a payload and present the
evidence of an answer, and the type of what a prover keeps. No published statement is stated over
this list, and no digest of a unit covers it. A statement of completeness names its prover by the
digest of the whole program. The making of an instance reads the list, so a scheme whose transport
or whose commitment is not in it has no instance (`CheckedScheme.deployed`).
[The library's list](../library/QuodLibrary/Provers.lean) makes provers at the uses and the
capacities at which the library's catalogue makes verifiers, gives the programs of a commitment
where the catalogue gives its check, and does neither anywhere else (`QuodLibrary.proves_iff`,
`QuodLibrary.commits_iff`).

The goals of a scheme are stated at a
[deployment](../demonstrandum/Demonstrandum/Statement/Deployment.lean), which is a value: what makes
the verifier and the prover of the programs of a scheme. A catalogue and the list beside it make one
of the choices of an author (`Catalogue.deployment`). The statement of a goal names one and reads
neither of the two. So it says in one way [which verifier it is
about](goals.md#from-an-assembly-to-a-game), whether the scheme is over the line, has a
commitment or gives its transcript as the proof. The unit of the line gives deployments: its
wrappers at a purpose, which is the root of the line, a format and a slot, with commitments or
without.

No unit declares a kind of oracle message. A scheme says what the messages are that it commits to,
and its deployment holds each kind whole, beside the unit that commits to it. So
[the library's catalogue](../library/QuodLibrary/Catalogue.lean) needs nothing for a new kind, and
two deployments that say another thing of a kind have two digests.

What is published [of each scheme](schemes.md#what-is-published-of-each) is a goal of the scheme that
holds, carried to an instance by one of two theorems, [`Instance.Sound.of_goal` and
`Instance.Complete.of_goal`](../demonstrandum/Demonstrandum/Publication.lean), for a scheme with no
setup. The goal holds at the scheme's deployment and at the model that the catalogue means by the
instance's choices, and the instance runs there. This is had in two ways.

Where a scheme is deployed over the line with no commitment, it is had from the record of its text and
the argument of its author ([`sound_of_record` and
`complete_of_record`](../schemes/QuodSchemes/Record/OverLine.lean)), and no assembly is written.

Where a scheme states its goals at an assembly, as the opened entry does, `Publishes.sound` and
`Publishes.complete` carry them. `Publishes` is what the instance and the scheme have in common:

- the language is this one, the deployment is closed, the functions that it names answer what its
  units declare, and it carries the verifier: it makes this one of the programs in it, at the purpose
  of its line and with the checks of its commitments;
- the catalogue means the scheme's model by the deployment;
- the verifier is the generated one;
- the naturals are the scheme's, and the published relation is what the scheme's relation computes.

Nothing is asked of the verifier's code beside. A goal is stated of an admitted scheme, so the
verifier is checked code that cannot stop. The model covers the goal, so the verifier takes as many
naturals as the scheme has. The deployment carries it, so it asks services alone. That it is a
program of the model and that every run of it ends with a verdict follow (`Publishes.runsAt`).

Beside `Publishes` the two take three parts of [the statement of a goal at the
assembly](goals.md#from-an-assembly-to-a-game): that the scheme is admitted, that the model covers the
goal, and that the goal holds.

Each theorem of either way takes the value of the goal's error at every budget, which is the bound: a
value that names no advantage of a solver, and that is below one for a player that asks nothing.
Soundness takes a claim that has no witness, and completeness one that has, with the generated
prover, which runs alone.

That what is published is a goal as it is written is a statement of its own,
[`GoalPublished`](../demonstrandum/Demonstrandum/Statement/Published/Goal.lean), about data: an
instance, a prover, the code of a relation, and a goal with the expression of its error. It says
that the instance has the goal's property for the relation that the code computes, with the value
of that error as the bound. With a smaller error, or the code of another relation, it is another
statement, which the proof does not give. Each published theorem of a scheme has its goal beside
it, under its own name with `_goal`, as `sound_opening_goal`. Those of sum-check have it at every
size alone, as `Table.sound_goal`.

What the record of a text gives of an instance and its theorems, and what the author proves beside
it, is said [on a page of its own](proving.md#from-the-record-of-a-text-to-what-is-published).

The digest stands for the instance as far as the hash has no collision. A theorem at a digest says
that some instance with that digest has the property. So whoever holds an instance has the theorem
of that instance, or two of the sequences of bytes that are hashed have one hash
(`Sound.holds_or_collides` in
[`Published.Laws`](../demonstrandum/Demonstrandum/Statement/Published/Laws.lean)). That nobody finds
two is an assumption, and no theorem says it of SHA-256.

**What is run** is the same code, with the functions that the deployment names in the place of the
random ones. [`Instance.verdict`](../demonstrandum/Demonstrandum/Statement/Published/Verdict.lean)
is what the verifier of an instance gives there of the bytes of a claim and the bytes of a proof: an
acceptance, a rejection, or no verdict. There is one only where the instance has what a published
theorem asks of it, but for one thing that the definition does not decide: that every run ends with
an acceptance or a rejection (`Instance.of_verdict`).

The game runs the verifier too, and the function that answers is the one difference between the two
runs ([`Publication/Verdict`](../demonstrandum/Demonstrandum/Publication/Verdict.lean)): at the tag
of the instance, a run in the game ends with the verdict where each answer that the verifier was
given is that of the functions that the deployment names. The run may begin in any state of the
game, such as the one that a player leaves.

There is such a run from each state in which the random functions hold no other answer to what the
verifier asks when it runs at the named functions, and from no other state. In the first state of the
game they hold none. Every claim and every proof has a verdict, at every instance of which something
is published (`Instance.RunsAt.verdict_isSome_iff`), and a claim is one sequence of bytes
(`Instance.isClaim_iff`). These laws hold at every catalogue. They take of its units that no two
operations of a hash ask its function at one input, that the hashes answer each operation that a unit
declares, that a verifier asks no operation beside these, and that the format of each supplied type
reads back what it writes and accepts nothing else. They are laws of what may happen, and none says
how likely it is.

The kernel decides a verdict on given bytes, so a theorem can say that the verifier of a digest
accepts them.

That the named functions are as good as random ones is an assumption. That `erat` gives the verdict
of an instance is compared on cases and not proved.

What a user needs to run a published scheme is a [release](releases.md): the bytes
behind the digests that its theorems name. It is written from the scheme and is no part of what is
trusted, since each item is taken by its digest.

## The components of a scheme

A scheme is made of three kinds of code, and each has its own theorem that the code behaves as
the theory says.

| Component | Its theory | What joins them | Its code | Proved |
|---|---|---|---|---|
| the programs generated from a description | the description itself | `Source` | generated, not written | yes, for every description |
| the line: messages as bytes, coins from a hash | `Theory/Line`, `Theory/Transport` | `Bridge/Table`, `Bridge/Line` | [`QuodLibrary/Transport`](../library/QuodLibrary/Transport) | yes |
| a commitment: an oracle message heard as a commitment, and each answer with its evidence | `Theory/Opening` | `Bridge/Opening` | [`QuodLibrary/Transport/Opening`](../library/QuodLibrary/Transport/Opening), [`QuodLibrary/Commitment`](../library/QuodLibrary/Commitment), and a commitment such as [`QuodLibrary/HashTree`](../library/QuodLibrary/HashTree) | the theory's transfer, the bound of the game of a hash, the laws of the wrappers and those of the tree's code, and that an honest run accepts, yes |

A scheme whose stage sends an oracle message rests on two statements about the wrappers in hand,
each made once over the code of a commitment: that the verifier accepts at most as often as the
theory accepts the proof, which its soundness takes, and that the verifier accepts what the prover
writes, which its completeness takes. The second is about a prover of the theory that draws nothing,
so a commitment that draws a salt is outside it. A scheme with no oracle message takes neither. The
[laws behind the two](proving.md#the-line-and-its-commitments) have their names on the page on what
is proved.

The wrappers are written once over the code of a commitment, which has two parts
([`Quod.Datum.Commitment`](../quod/Quod/Datum/Commitment.lean)). What a verifier has is the type of
a commitment, the type of the evidence of an answer, and the program that checks an answer at a
position. What a prover runs is the two programs that commit to a payload and present the evidence,
with the type of what it keeps between them. Soundness takes of the first part that it is a check of
the theory's rules, with the bound of the game of those rules, and it says nothing of the second.
Completeness takes of the second that it is a prover of these rules. The library has the code of
three commitments. Of the binary hash tree and of a hash of the whole payload the laws of the three
programs are proved; of the payload in the clear, the laws of its rules, whose game no player wins.

## What has no code yet

The gate of a release has no module: tests and scripts check what is [released](releases.md). Of the
properties, the two of zero knowledge and strong unforgeability have no template, so [the statement
of a goal with one of them](holes.md#bodies-that-stand-in) is false. Of the protocols, there is no
proximity test, and no scheme joins sum-check to a commitment: its verifier reads the whole claim.

These have no declaration yet:

- the canonical bytes of descriptions, linked items and schemes;
- the generic part that forks an adversary at a query, whose key a reduction may name (a goal with
  such a reduction is not covered, and its statement is false);
- a decoder of a coin of a sequence and of a tuple from a slot, with the bias of a slot stated for
  it (until then the line refuses those coin types, as it refuses a primitive type whose values the
  library does not rank, and no model covers a goal over the line of a scheme whose hearer draws
  one).
