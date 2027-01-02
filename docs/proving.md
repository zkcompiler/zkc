# What is proved once, and what an author proves

This page is for whoever proves something of a scheme, or changes what the proofs rest on. It says
what is proved once, of descriptions, of commitments and of the records that texts give, and what is
left to an author. [The rules of a text](language.md#the-rules-of-a-text) are the part of a proof
that is written from the text, and [the architecture
page](architecture.md#what-is-published-of-a-scheme) says what a published theorem states.

## What a generated program means

What a program means is proved in one of two ways. A law of descriptions says it of every
description, at every number of rounds: the program of a group of roles is the run of the group
(`ResolvedDescription.roleProgram_run`), the hearer is the hearing of the description
(`hearing_code`) and the decision, read as deciding, is its decision fold (`roleDecision_code`). Or
`cbv` computes the program that projection gives, and its meaning at a claim is computed from there.
That needs a fixed number of steps, and it gives the values that a proof goes on with. A scheme runs
these programs restricted to what they reach, which keeps their meaning, so the two laws hold of
what it runs (`ResolvedDescription.roleProgram_run`, `roleDecision_code`).

## The interaction of a description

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

## Bounds of what the public verifiers hear and draw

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

## A description of one round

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

## The line and its commitments

A deployment over the line gives each kind of oracle message a commitment, and makes the verifier
and the prover two wrappers of the line in hand around the generated programs. That the verifier
accepts every proof that the prover writes of a claim and a witness is
proved once, for every commitment whose programs are a prover of the theory that its rules accept
(`accepts_of_inHand`). The goal of completeness of a scheme whose generated programs are the two
wrappers follows from it with no error
(`Demonstrandum.Opening.ServiceTable.complete_of_accepts`). The goal of completeness of
`QuodSchemes.OpenedEntry` is that at the binary hash tree.

The meanings of the two wrappers in hand are the stage under the handler that checks the
commitments, read by the line's reader (`verifierInHand_process`), and the line's sender at the
speaking group under the handler that commits (`senderInHand_process`). The verifier accepts at most
as often as the theory accepts the proof on the line (`reads_of_inHand`), which is what the goal of
soundness of a scheme takes. The commit, the check of a path and the siblings of a position of the
binary hash tree are those of the theory's tree (`treeCommit_law`, `treeCheck_law`,
`presentMeaning`).

That a block of slots is within the bias of a slot to the power of the capacity of uniform coins is
proved (`slotDraw_within`), and so is the bias of a slot of bytes, whose coin is the residue of its
bytes (`slotCoin_within`).

That no path of the meaning of code that the check of totality admits ends
with a stop, at any reply, is proved (`meaning_neverStops`), and with it the totality of an
admitted verifier, the totality of the hearer and the reading of the decision of a scheme
deployed over the line. The bound of a check that is the verifier of a hashed line, on which the
goal of a verifier on hashed lines rests, is proved (`OracleTable.line_bound`), and so is the
law of the sender of the line, the prover that the deployment makes: its run is the speaking
group's program under the writer of a proof of the theory (`senderInstance_process`). The
transfer of rules all of whose labels extract, on
which the goal of soundness of a scheme with a commitment rests, is proved
(`Rules.committed_le`): one noted play is coupled with the player built for it in the ideal game
and with the player built for it in the game of the commitments. The bound of that game over a
hash is proved (`Hash.bounded`): each draw of the hash breaks what the state of the hash keeps
with at most the increase of a potential, and where the state keeps it no claim is broken. Of a
binary hash tree it takes that a path verified against a root noted is a path of the vector
extracted at the root's log (`Opening.Tree.sound`).

## From the record of a text to what is published

Where a scheme is deployed over the line with no commitment, both published statements follow from
the record that its text gives ([`sound_of_record` and
`complete_of_record`](../schemes/QuodSchemes/Record/OverLine.lean)), and with them the goals of the
record (`published_sound`, `published_complete`). The instance and its prover are what the record
makes at a catalogue, with what makes provers beside it
([`Quod.Datum.Scheme.made`](../schemes/QuodSchemes/Record.lean)); the slot, the capacity and the
number of blocks of coins are functions of the record. Making the two has checked the record: that
it has one protocol, which is admitted at the naturals, that the relation is one of its claim, which
is data and has a value, and that the two programs are checked code, which the model then runs
(`Quod.Datum.Scheme.of_made`, `runsAt_of_made`, `runsProver_of_made`). The two theorems ask none of
this: each part is had from a theorem on what making the two has checked. Two things are given
beside it:

- what making the two does not say, which the kernel decides of the record and which reads neither
  the instance nor what the catalogue means: the line's unit carries, nothing is committed to and no
  other unit in use counts queries (`overLine`), the goal is one of the property with no reduction
  and no algorithm (`plainGoal`), and for completeness the program that speaks takes a witness of
  the relation, and says, hears a coin and samples (`lineProves`);
- the argument of the author about the hearer, the decision and the program that speaks, at whatever
  model the catalogue means by the choices: that the relation computes the published one, with a
  record of soundness round by round (`Argues`) or with the honest run passing (`Honest`).

Completeness asks one thing more of what makes provers: that it holds the line's unit under its
name, as the catalogue does. This is also what gives that a slot has room for each coin of the
verifier (`deployed_of_overLine`): making the two takes the word of what makes provers for which
coins are drawn, and the line's own unit says what the line does. Soundness does not ask it. Beside
another unit under that name, one which says that every coin is drawn, a record can make an instance
whose slot has no room for a coin
([`Record.Checks`](../schemes/QuodSchemesTests/Record/Checks.lean), `room_by_word`). The theorem of
soundness holds of such an instance (`narrow_sound`) and says little, since the verifier rejects
where it comes to such a coin
([`Transport.Undrawn`](../library/QuodLibraryTests/Transport/Undrawn.lean), `accepts_none`).

The author states nothing about the table of the line or the generated programs. Of the deployment
the author says which model the catalogue means by the choices, since the argument is about that
model. The equality of two logarithms says it by the units that the catalogue places at the uses of
its text (`placed`, a private theorem of `QuodSchemes.EqualLogarithm.Published`), with no assembly
written. This is open to every record whose one protocol is a round that commits to nothing
([`Argues.of_placed` and `Honest.of_placed`](../schemes/QuodSchemes/Record/Round.lean)): its author
proves one statement of the round for soundness and one for completeness.

Where the choices are the line and one unit beside it that counts no query, the units are said once
for every such record, and the protocol may have any shape
([`OverUnit`](../schemes/QuodSchemes/Record/OverLine/Soundness.lean)). The arithmetic of a field is
such a unit, and so is a group with its scalars
([`UnitAt`](../library/QuodLibrary/Catalogue/UnitAt.lean)). The author names no model: evidence of
the protocol at typed values, wherever the operations of the unit are, publishes the goal of
soundness, and that its speaking roles pass publishes that of completeness. Most of it is
[written from the text](language.md#the-rules-of-a-text), as it is for
[sum-check, a tree of products and a circuit](../schemes/QuodSchemes/SumCheck/Published.lean).

Where the deployment has commitments, the scheme proves its goals, and the rest is had from the
record as well, at a catalogue that holds the line's unit under its name
([`publishes_of_made`](../schemes/QuodSchemes/Record/Instance.lean)). That the record makes the
instance has checked each part of `Publishes` but what the relation computes. A scheme says beside
it what the choices mean and which types its relation takes, of which the witness has to be data
(`typed_of_made`). The generated prover is then the one that the games run (`prover_of_made`), where
it takes a witness of the relation's type: making the instance compares the claim of the relation
with that of the protocol, and not the witness, which soundness reads of the relation alone.
