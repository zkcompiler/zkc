# Reading a selected goal

Which program runs, what does a challenge query mean, and which requests
count toward the error? The answer is part of the statement a reader checks.
For equal ratio the two final theorems refer to the same scheme and request.

| Position | Theorem in `QuodSchemes.EqualRatio` | Bound |
|---|---|---|
| 0 | [`Soundness.sound`](../schemes/QuodSchemes/EqualRatio/Soundness.lean) | `(q + 1) / card F` for a player allowed `q` challenge requests |
| 1 | [`Completeness.complete_holds`](../schemes/QuodSchemes/EqualRatio/Completeness.lean) | zero probability of failure on a related claim and witness |

Here `F` is a finite field with decidable equality and a uniform sampler.
The [text](../schemes/QuodSchemes/EqualRatio/equal_ratio.quod) says the protocol, the
checks that it calls and the relation, and the
[data](../schemes/QuodSchemes/EqualRatio/Datum.lean) is
[written from it](language.md#the-data-of-a-text). The
[statement](../schemes/QuodSchemes/EqualRatio/Spec.lean) has both goals, makes
a checked scheme of all this, states its goals at the deployment whose proof is the
transcript, and instantiates the denominator with the cardinality of that field. Its
verifier and prover are not entries: they are
[generated](../schemes/QuodSchemes/EqualRatio/Generated.lean) from the
description by projection. It fixes the assembly of
units, sampling and services. Neither theorem takes an interpretation or
an oracle handler as a parameter.

## From names to a game

1. A [request](../quod/Quod/Datum/Selection.lean) lists versioned units, services
   with their ports and charge keys, and problem names, in order. Each unit can
   depend on other declarations while supplying only its own meanings.
   [Ownership](../demonstrandum/Demonstrandum/Statement/Ownership.lean)
   checks the fragments against the common vocabulary and requires one owner per
   declaration. A port must name the owner at the installed version. Instance
   names, charge keys and routed operations are unique in their respective lists.
2. [`Assembly.resolve`](../demonstrandum/Demonstrandum/Statement/Assembly.lean)
   compares the entire request to the approved assembly and checks the assembly
   itself. An extra public port would change the player's interface. The check
   therefore includes ports unused by the code. Core and kind operations have
   fixed routes.
3. The [registry](../demonstrandum/Demonstrandum/Statement/Registry.lean)
   checks a request before it interprets it: the arity, the range and the
   canonical form of each argument of a unit, and no unit named twice. Two
   arguments that a reader would read alike are two requests, and one of them
   is refused. Only then does the registry denote a set of models. The
   registry of an assembly knows only the request of the assembly's names,
   with no argument, and only when the assembly is valid. A request of names
   fixes the units within one assembly.
4. A [deployment](../demonstrandum/Demonstrandum/Statement/Deployment.lean)
   makes the verifier and the prover of a scheme out of the programs that
   projection gives. The statement of a goal takes the deployment that it is
   made at as a value: the two functions on programs, and what is asked beside
   them, which are the most coins of a block, the types whose coins can be
   drawn, given how many values each primitive type has, the kinds of oracle
   message that are committed to and whether the verifier hears the prover as
   it speaks. It holds nothing of a model, so a statement asks each model for
   its own numbers of values. Two deployments are the statement layer's, that
   of the transcript and that of a channel. A unit gives others: the one over
   the line is written out at a purpose, a format and a slot, with a commitment
   for each kind of oracle message. So two statements at one assembly may speak
   of two verifiers, each says of which one, and no unit of the assembly
   changes that. An author chooses a deployment by the names of units, and a
   [catalogue](../demonstrandum/Demonstrandum/Statement/Catalogue.lean) that
   has the units gives what the choices make. Beside a scheme over the line
   it is proved that the library makes of the choices of its text the
   deployment that its goals are stated at.
5. The [checked scheme](../demonstrandum/Demonstrandum/Statement/Scheme.lean)
   is admitted at a deployment by a Boolean check: every stage
   typed with public verifiers that only hear, and taking no natural, family or
   key of an interface from its instance (a statement reads a stage by the
   signature of its source, which is the stage's own only then; a description
   that takes such arguments is a stage as the child of one that takes none),
   a commitment of the deployment to exactly the kinds of oracle message that
   the stages declare (each declared kind once, and no other),
   the widest block of coins of the claim's hearer, read off its demand at the
   scheme's naturals, within the capacity of the deployment, the relation of
   the claim's type, the claim's protocol in the shape that the games take, the
   setup's generated keys taking what the games
   give them (the empty tuple as the claim and as every role's witness, at the
   scheme's naturals and the addresses of the roles; the setup of the games
   reads the same shape, so a scheme whose keys are of another has no game and
   is not admitted), and a verifier generated, which is checked code that
   cannot stop, as the prover is where the deployment makes one. A
   model covers a goal position when the
   [template](../demonstrandum/Demonstrandum/Statement/Template.lean) of its
   property prepares what its
   [game](../demonstrandum/Demonstrandum/Statement/Games.lean) takes: the
   generated programs at the calling convention of the game, the setup or the
   key generation, and for knowledge a constructed extractor at a scheme with
   no setup, whose generic part the registry marks as applying at every face of
   an extractor and whose code takes the port of an extractor; when the code
   that the game runs at what was prepared (the verifier and the relation, and
   also the prover for completeness and for unforgeability and the keys after
   a setup) is checked code that the model runs at the scheme's naturals; when
   no two classes of the game have one name, the model's and the game's own
   (the signing oracle of unforgeability) together, so that a budget gives
   each class its own number; when every count that the goal states of a
   constructed algorithm has a value at the scheme's naturals, also under a
   multiplier that is zero, and reads the budget at classes of the game only;
   when every constructed algorithm of a reduction names a part of the
   theory's registry and has a code part that the part can call (checked
   code that takes the scheme's naturals and performs no operation), every
   problem is the model's, no two classes of the
   problem's game have one name, and what the reduction states of its solver
   names classes of the problem's game, each once; when every term of the
   bound has a value, where a count may name a class of the game; and when the
   deployment draws every type of coin of the claim's hearer, where a primitive
   type has as many values as the model gives it (over the line, a number that
   the bytes of a slot reduce to). A covered goal has a game at every budget
   (`Template.game_of_prepared`), and every count that it states has a value at
   every budget (`Model.counts_of_coversConstructed`,
   `Model.counts_of_coversReduction`); of a class of the problem's game that a
   reduction does not state, its solver asks nothing. Coverage does not fix that a
   reduction's part builds a solver: whether a part applies between the face
   of the game and the face of a problem is an equality of faces that no check
   of data decides, so a covered goal with a reduction may build none, and then
   it claims what is false. A goal over a channel is not covered: coverage runs the verifier alone in the
   model's world, which does not answer what it hears. The calling convention
   is part of the check: the verifier returns the empty tuple. A verifier that returns a
   Boolean has no game, whatever it returns. A missing parameter, arithmetic
   underflow, division by zero or an unknown counter fails coverage even
   inside a product by zero.
6. `Assembly.statement` is the statement with admission (`Stated`) at the
   registry of the assembly's one model and at a deployment. The goals of
   equal ratio are stated at the deployment whose proof is the transcript.
   The one model must cover the goal, as in step 5, and the
   [goal](../demonstrandum/Demonstrandum/Statement/GoalStatement.lean) must
   hold in it. A scheme has one relation, which every template reads, so two
   goals cannot claim two relations. A game with no setup tests the relation
   only at a claim and a witness that are values of their types (after a
   setup, the claim is the pair of the setup's public output and a statement
   of its type). Every game reads a value that code hands on at its type
   (`Model.runsAt`): the honest prover's proof at the proof type, the setup's
   public output and the roles' results at theirs, and the signer's secret at
   the witness type; a value that does not read ends the run as a fault does,
   and where the model runs the code, which reads the world's table rightly,
   at values of its parameters, the typed run is the run. The extractor of a goal of knowledge gives a witness of the
   witness type or none, and a value that its code gives outside that type is
   no witness. So the statement of a goal of
   knowledge gives the statement of a goal of soundness with no constructed
   algorithm and the same reductions and error
   ([`goalStatement_soundness_of_knowledge`](../demonstrandum/Demonstrandum/Bridge/Goal/Knowledge.lean)).
   Four failures stay apart: a malformed
   scheme, a refused request, a model that does not cover, a goal that is
   false. Admission alone is `Admits` and claims no security.
   `Stated.registered` gives the statement over the registry without admission,
   `stated_iff_admits` makes the statement those two together, and
   [`Assembly.statement_iff`](../demonstrandum/Demonstrandum/Bridge/World/Assembly.lean)
   reads all the conditions out.
   The equal-ratio [`statement_iff`](../schemes/QuodSchemes/EqualRatio/Installation.lean)
   identifies the unique request and model at either position. A refused
   request gives a false statement. A well-defined bound can still be
   uninformative. Coverage makes no claim of tightness or of the existence of
   related inputs.

A goal with a reduction names the generic part of the theory's
[registry](../demonstrandum/Demonstrandum/Statement/Generic.lean) that builds
its solver from a player, around a code part of the scheme; the goal states
strict counts of the runs, the calls and the solver's queries. A part reaches
the adversary only by runs and the code part only by calls.

The [safety results](../demonstrandum/Demonstrandum/Bridge/World/Coverage.lean)
apply to every submitted value, even an unrelated claim and witness. Of the
coverage of a goal they read two parts: that the template prepares the game,
and that the model runs the game's code.
`Model.verifier_safe_of_prepared` excludes a fault in the generated verifier
on any value of its parameters in any starting state, where the verifier
reads the world's table rightly (`Execution.readsRightly`, decided on the
code): it makes no handle, or its operations hold no query of a kind, so the
queries of a kind that it runs are answered by its own packages. Coverage does
not fix it: a deployment may put the verifier under a package that makes
handles, and coverage routes the verifier's queries of a kind to the
table. For completeness,
`Model.honest_safe_of_prepared` also excludes a fault in the generated prover
that reads the table rightly: when it returns, its value reads at its result type,
and the equal-ratio
[entries](../schemes/QuodSchemesTests/EqualRatio/Entries.lean) run the
verifier without a fault on that very value in the state the prover left.
This still permits stops and rejections.
The verifier returns the empty tuple. Its verdict is how its run ends:
a return accepts and an explicit rejection rejects. A stop or a fault
gives no verdict, and the game of soundness counts it for no one.
A verifier is total (`Model.total`) where no run from any state ends
without a verdict. The
[check of totality](../quod/Quod/Datum/Check/Total.lean) admits code with no
exit `stop`, no guarded function and no natural that may have no strict value;
`Model.total_of_stopFree` makes a verifier that it admits and that reads the
table rightly total: no path of the meaning of admitted code ends with a stop
(`meaning_neverStops`).

Names have meaning relative to the fixed assembly. Reusing the same spellings
in another assembly does not establish equality of the meanings. The
[substitution tests](../schemes/QuodSchemesTests/EqualRatio/Substitution.lean)
try a product that is always zero and a fresh draw on every challenge.
Neither replacement is in the set of models that the registry denotes at the
approved request.

## What the two proofs use

A claim `(g, h, u, v)` is true when some `x` satisfies `u = xg` and `v = xh`.
A proof contains a commitment `(a, b)` and a response `z`. For the challenge
`c`, the verifier checks `zg = a + cu` and `zh = b + cv`. The
[code equations](../schemes/QuodSchemes/EqualRatio/Code.lean) follow these
computations through the interpreter. The
[service equations](../schemes/QuodSchemes/EqualRatio/Services.lean) identify
the exact input `((g, h, u, v), (a, b))` to the
[typed random oracle](../library/QuodLibrary/Hash/Spec.lean).

The player may sample and query the oracle before submitting values.
Player and code share the same cache. Every challenge request by the player
uses one unit of `q`, including a cache hit. A private sample uses none.

Two results hold for any valid assembly. [`Assembly.player_cases`](../demonstrandum/Demonstrandum/Bridge/World/Ownership.lean)
classifies a public request as a private sample or a request charged to
exactly one service. [`Assembly.player_run`](../demonstrandum/Demonstrandum/Bridge/World/Services.lean)
shows that even a player choosing later requests from earlier replies
can run with just the sampling and ideal services. Keeping the initial
service state fixed, removing the wire and message table preserves the
output and final service state. In the full run both records stay intact.

The [two-port tests](../library/QuodLibraryTests/Hash/Replies.lean) compare
all possible replies for a small output type. They distinguish a shared cache
from a reset, separate instances and a projection that discards its input.

- **Soundness.** A player wins on a false claim if the verifier accepts it.
  A stop or a fault counts for no one. Two different accepting challenges
  for the same commitment would yield a witness. The
  [interaction proof](../schemes/QuodSchemes/EqualRatio/Protocol.lean)
  uses this fact. The code proof translates the player's queries to the
  corresponding cells in the state restoration game, preserving the winning
  probability and bounding the number of queries. The final check accounts
  for the additional challenge in the bound. A
  [player that asks nothing](../schemes/QuodSchemesTests/EqualRatio/NoQueries.lean)
  attains the bound at `q = 0`. On the false claim `(0, 0, 1, 0)` the all-zero
  proof passes exactly when the verifier draws zero.
  A [player that asks once](../schemes/QuodSchemesTests/EqualRatio/OneQuery.lean)
  asks for this challenge first. It keeps the claim if the answer is zero
  and otherwise switches to `(0, 0, 0, 1)` with the same proof. The referee
  reuses the cached zero in the first case and draws afresh in the second.
  This strategy costs exactly one query and wins with probability
  `p + (1 - p) * p` for `p = 1 / card F`.
- **Completeness.** A player wins when a related claim and witness fail to
  produce an accepted proof. The prover and verifier see the same challenge
  at the same input even after the player's earlier requests. The proof
  follows the evaluated prover and verifier in sequence.

## Scope

The example uses generated code, deployed with no coin, and classical, typed oracle
access. The verifier and the prover take a byte tag but the oracle input omits
it. The example uses no serialization, deployed hash, quantum queries, setup or
reduction.
A new deployment must justify the transcript, challenge distribution and
any extra error. The [Schnorr scheme](../schemes/QuodSchemes/Schnorr/Spec.lean)
has a setup and states unforgeability with a reduction to the discrete
logarithm, at a generator whose multiples by the scalars are the group, each
once; it is no selected goal: its game is prepared, but the registry has no part that
forks the adversary, so no model covers the goal and the
[goal as worded is false](../schemes/QuodSchemesTests/Schnorr/Statement.lean). These proofs do not establish post-quantum security or
cover a native implementation. The [decision results](composing-code.md#reading-a-decision)
for generated programs are separate.

`QuodSchemes.EqualRatioLine` is the same protocol deployed over the line, with the same check and
relation: its proof is bytes, and its challenge is reduced from a hash of the bytes heard. Its two
goals are [stated](../schemes/QuodSchemes/EqualRatioLine/Spec.lean), with the error of soundness
`(q + 1) / card F` times the ratio of the bias of a slot. Its goal of completeness is
[proved](../schemes/QuodSchemes/EqualRatioLine/Completeness.lean) with no error (`complete_holds`),
at every width of the slot whose bytes reduce to the number of elements, whatever nonce the prover
draws. Its goal of soundness is
[proved](../schemes/QuodSchemes/EqualRatioLine/Soundness.lean) at the same widths (`sound_holds`):
at a claim with no witness and a commitment, at most one field element is a coin with an accepted
response. Neither goal is selected. Both are
[published](../schemes/QuodSchemes/EqualRatioLine/Published.lean) of the instance over the integers
modulo a prime (`sound`, `complete`), at every slot of at most `2 ^ 37` bytes that reduces to the
prime and where the checks that compare sizes are decided, and every number of bytes that holds its
residues; and as theorems that name the instance by its digest at the integers modulo
`2 ^ 255 - 19` and a slot of 64 bytes (`sound_p25519`, `complete_p25519`).

The goal of soundness of `QuodSchemes.RepeatedRound`, a loop of calls of a round deployed over
the line, each at a challenge below a size, is not selected: its [statement at the scheme's
assembly](../schemes/QuodSchemes/RepeatedRound/Soundness.lean) (`sound_holds`, at every count
of rounds and every top value whose size a slot of one byte reduces to, a size up to sixteen or
a power of two up to 256, with the error of the queries and the rounds each at one in the size
times the ratio of the bias of a slot, seventeen sixteenths; the error is at most one half
where seventeen times the queries and the rounds are at most eight times the size, `error_half`,
and a size is at most 256) composes the protocol's export from
the round's record through the protocol's blocks, and it rests on no [hole](holes.md): the
tie between the decision's fold and the code that projection gives, and the tie of a group's
program to its run, over which the hearer hears as the description does, are proved. Its goal of
completeness is not
selected either: its
[statement at the scheme's assembly](../schemes/QuodSchemes/RepeatedRound/Completeness.lean)
(`complete_holds`, at the same naturals) follows from the bound of the speaking group's program
against the hearer and the decision, composed round by round from the bound of a round, with no
error, and it rests on no hole. At two rounds and challenges of a whole byte the two are
[published](../schemes/QuodSchemes/RepeatedRound/Published.lean), as theorems that name the
verifier by the digest of its instance and no scheme (`sound_bytes`, `complete_bytes`): a player
that hashes `q` lines makes the verifier accept the false claim with a chance of at most
`(q + 2) * (17 / 16) / 256`, and the proof that the prover gives of the true claim is always
accepted.

No goal of a scheme with a kind of oracle message is selected. A deployment over the line gives each
kind a commitment: a unit whose code commits to a payload, presents the answer at a position with
its evidence, and checks an answer and its evidence against the commitment. The library has three
such units, a binary hash tree, a hash of the whole payload and the payload in the clear, and the
hashes of a use and the type of its digests are declared under the key of the kind. Such a
deployment (`QuodLibrary.Transport.committedDeployment`) makes the verifier and the prover two
wrappers of the line in hand around the generated programs. The prover says a commitment where
the speaking group sends an oracle message, and the answer with its evidence where the decision asks
it; the verifier hears both, so no number of commitments or of queries is part of a deployment.

The goal of soundness of a scheme so deployed follows from four routes
(`Demonstrandum.Opening.goal_of_deployed`). The first enters at the game over wire messages, the
chunks of the line. It takes the comparison that the run of the verifier in hand accepts at most
as often as the theory accepts the proof on that line, which is proved once, for every commitment
whose check decides what its rules check (`QuodLibrary.Transport.reads_of_inHand`). The check is
read as a test of typed values that the code itself gives, for every checked code that serves its
kind, where the vocabulary declares the kinds and their keys are apart
(`Demonstrandum.Opening.testOf`, `checkShare_of_code`), and the prover's two programs likewise
(`programsOf`, `commitShare_of_code`). The second goes
from that game to the ideal game, where the payload of a commitment is what the rules extract from
the queries of the hashes made until the commitment was first said, and to the game of the
commitment alone. The third is the author's evidence at the ideal game, and the fourth the bound
of the game of the commitment.

The goal of soundness of `QuodSchemes.OpenedEntry` instantiates it, and is not selected. The claim
is a Boolean, and the relation is that the claim is true and every entry of the vector is zero,
the one relation of the scheme's goals; the prover sends one oracle message, a vector of four
naturals of a kind of fixed vectors, committed by a tree over digests of 32 bytes, and the
verifier draws one block of three coins, two positions below the length and a natural below the
size `2 ^ 128`, asks the vector at the sum of the two positions below the length, which the told
check computes by the core's sum of two positions and its split of a position below a product, and
accepts where the answer is the natural drawn, or the claim is true and the answer is zero. Its
[statement at the scheme's assembly](../schemes/QuodSchemes/OpenedEntry/Soundness.lean)
(`sound_holds`, at a table of the line's hash and the tree's hash, with the error one in the size
at the lines asked and four more, times the ratio of the bias of a block of three slots, and the
loss of the tree's hash) takes the author's evidence from the record of the ideal interaction at
one block, with the error one in the size whatever the positions drawn. The error of the deployed
route is computed (`deployed_error`) and is at most the goal's at every budget (`stated`): the
opening costs three hashes, where the goal's error counts six more than are asked. It rests on no
[hole](holes.md). At a budget of at most `2 ^ 64` lines and at most `2 ^ 64` queries of the tree's
hash the stated error is at most `2 ^ -60` (`error_real`). The bytes of a digest and the size of
the natural drawn give this: the same formula (`errorWith`) is above one at a digest of one byte and
three queries of the tree's hash, and at a natural drawn below 256 and `2 ^ 64` lines
(`errorWith_small`). The goal counts three queries of the tree's hash more than the route, so its
error is above the route's, and at one budget the tests show the error of the route below one and
the goal's above it. A player that commits the vector of zeros and makes the false claim is accepted
at the ideal interaction with exactly one in the size, at every two positions; at the
positions one and two, the false claim is accepted exactly at the
entry at three ([tests](../schemes/QuodSchemesTests/OpenedEntry/Soundness.lean)).

Straight-line knowledge of the scheme is stated at the ideal game of its commitment
([knowledge](../schemes/QuodSchemes/OpenedEntry/Knowledge.lean), `knows_at_table`), where the
player says each payload beside its commitment and no hash is asked, so the bound is the same at
commitments of any type (`knows_bounded`). The extractor reads the vector of the commitment heard
first, and the state-restoration game of knowledge, won where the decision accepts and the vector
read is not in the relation, is bounded by the cells asked and one at the error of a block, three
in four and one in `2 ^ 130`, times the ratio of the bias of the block's slots at
the scheme's table. The check reads one entry, so a vector zero at all
positions but one passes with a true claim wherever the sum of the positions is a zero; the
record's error is that chance over the block's three coins, which a player attains exactly, not a
union over the coins. It rests on no hole. The stated bound is below one only at a budget of no
cell asked (`knows_range`): from one cell on it is above one, so at the scheme's length of four
and size of `2 ^ 128` it says something of a player that asks nothing only. The bound of soundness
that knowledge gives is weaker than the direct one: at the scheme's table the error of the
evidence of soundness, one in the size a block at the same ratio, is below the bound of knowledge
([tests](../schemes/QuodSchemesTests/OpenedEntry/Knowledge.lean)); the theory carries a bound of
knowledge to soundness at the model's games (`Model.sound_bounded_of_knows`) and not at the ideal
game. Not stated: knowledge at the game over wire messages, and the goal of knowledge of the model
at the scheme's assembly, whose extractor is code that performs no operation called on the proof,
which holds the root and one opening and not the leaves.

The ideal interaction accepts a related claim with no error
([completeness](../schemes/QuodSchemes/OpenedEntry/Completeness.lean), `ideal_accepts_related`):
where the payload committed answers each entry of the witness, the vector of zeros, the decision
gives the empty tuple at every two positions and natural. It rests on no hole. The payload of a
witness is the witness itself (`witness_readsBack`); the relation that some entry is zero would
admit a witness that the ideal decision refuses
([tests](../schemes/QuodSchemesTests/OpenedEntry/Completeness.lean)).

The goal of completeness of `QuodSchemes.OpenedEntry`, with the error zero, is not selected. Its
[statement at the scheme's assembly](../schemes/QuodSchemes/OpenedEntry/Prover.lean)
(`complete_holds`) follows from the statement that the verifier in hand accepts every proof that the
prover in hand writes (`QuodLibrary.Transport.accepts_of_inHand`), every premise had at the scheme.
At every table the programs of the tree are a prover of the theory whose openings its rules accept,
and the test of an occurrence decides what the rules check. The speaking group is the prover of its
round by the theorem on the class (`Demonstrandum.Source.Round.Prover.of_round`), from what the
scheme says of the round, that it completes at a related claim and witness ([speaking
group](../schemes/QuodSchemes/OpenedEntry/Speaker.lean), `opening_completes`). So the program that
projection gives of the group ends the hearing at a transcript that the ideal decision accepts
(`speaker_ends`). A slot of 32 bytes gives each coin, since the hearing draws one block of two
positions below four and a natural below the size. The statement is proved and rests on no hole. The
verifier in hand accepts the honest proof at fixed test functions
([tests](../schemes/QuodSchemesTests/OpenedEntry/Prover.lean)). The conclusion fails at a speaking
group that commits another vector than its witness. The premise of the speaking group fails at one
whose transcript gives the second position in place of the first: the verifier refuses its proof of
the vector five, zero, zero, zero, and at the vector of zeros, the one witness, its proof is that of
the scheme's prover, since a proof writes no position and every leaf of that tree is the same
([tests](../schemes/QuodSchemesTests/OpenedEntry/Speakers.lean)).
