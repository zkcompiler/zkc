# Reading a selected goal

Which program runs, what does a challenge query mean, and which requests
count toward the error? The answer is part of the statement a reader checks.
For equal ratio the two final theorems refer to the same scheme and request.

| Position | Theorem in `QuodSchemes.EqualRatio` | Bound |
|---|---|---|
| 0 | [`Soundness.sound`](../schemes/QuodSchemes/EqualRatio/Soundness.lean) | `(q + 1) / card F` for a player allowed `q` challenge requests |
| 1 | [`Completeness.complete_holds`](../schemes/QuodSchemes/EqualRatio/Completeness.lean) | zero probability of failure on a related claim and witness |

Here `F` is a finite field with decidable equality and a uniform sampler.
The [data](../schemes/QuodSchemes/EqualRatio/Datum.lean) include the linked
verifier, prover, relation and both goals. The
[statement](../schemes/QuodSchemes/EqualRatio/Spec.lean) instantiates the
denominator with the cardinality of that field. It fixes the assembly of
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
2. [`Assembly.resolve`](../demonstrandum/Demonstrandum/Statement/Selection.lean)
   compares the entire request to the approved assembly and checks the assembly
   itself. An extra public port would change the player's interface. The check
   therefore includes ports unused by the code. Core and kind operations have
   fixed routes.
3. `Assembly.select` checks the actual goal position. It checks the verifier
   and relation, and also the prover for completeness. It checks static arity,
   service coverage, the empty interface of the relation, the input and result
   types needed by the [game](../demonstrandum/Demonstrandum/Statement/Games.lean)
   and every term of the bound. The calling convention is part of the input
   check: the verifier returns the empty tuple, and the scheme declares no key
   generation. A verifier that returns a Boolean has no game, whatever it
   returns. A missing parameter, arithmetic underflow,
   division by zero or an unknown counter fails selection even inside a
   product by zero. Reductions and problem rosters are refused until there
   is a solver construction. [`Model.bound_of_covered`](../demonstrandum/Demonstrandum/Bridge/Selection.lean)
   gives a value at every budget and shows that only the installed counters
   can affect it. [`Model.game_of_covered`](../demonstrandum/Demonstrandum/Bridge/Selection.lean)
   gives a game with a player for every budget, including zero. A soundness player
   submits a proof. Only a completeness player needs to submit a witness.
4. `Assembly.statement` is the statement with admission (`Stated`) at the
   [registry](../demonstrandum/Demonstrandum/Statement/Registry.lean) of the
   assembly's one model. The registry knows only the request of the
   assembly's names, and only when the assembly is valid. Admission requires
   that every goal of the scheme carries the same relation, which belongs to
   the scheme. The one model must cover the goal, as in step 3, and the
   [goal](../demonstrandum/Demonstrandum/Statement/GoalStatement.lean) must
   hold in it. Admission alone is `Admits` and claims no security.
   `Stated.registered` gives the statement over the registry without admission,
   `stated_iff_admits` makes the statement those two together, and
   `Assembly.statement_iff` reads all the conditions out.
   The equal-ratio [`statement_iff`](../schemes/QuodSchemes/EqualRatio/Installation.lean)
   identifies the unique request and model at either position. A refused
   request gives a false statement. A well-defined bound can still be
   uninformative. The selection check makes no claim of tightness or of
   the existence of related inputs.

The [safety results](../demonstrandum/Demonstrandum/Bridge/Selection.lean)
apply to every submitted value, even an unrelated claim and witness.
`Model.verifier_safe_of_covered` excludes a fault on any verifier input in
any starting state. For completeness, `Model.honest_safe_of_covered` also
excludes a fault in the prover. When it returns, its value reads at the
proof type and the verifier can run without a fault on that very value
in the state the prover left. This still permits stops and rejections.
The verifier returns the empty tuple. Its verdict is how its run ends:
a return accepts and an explicit rejection rejects. A stop or a fault
gives no verdict, and the game of soundness counts it for no one.
`Model.unrejected` is the game in which the verifier does not reject a
false claim. It counts a missing verdict for the player.
`Model.sound_bounded_of_unrejected` makes every bound of it a bound of
soundness. Where the verifier is total (`Model.total`: no run from any
state ends without a verdict), `Model.sound_eq_unrejected_of_total` gives
the two games the same advantage for every player.

Names have meaning relative to the fixed assembly. Reusing the same spellings
in another assembly does not establish equality of the meanings. The
[substitution tests](../schemes/QuodSchemesTests/EqualRatio/Substitution.lean)
try an equality that always succeeds and a fresh draw on every challenge.
Neither replacement is the result of selection at the approved statement.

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

Two results hold for any valid assembly. [`Assembly.player_cases`](../demonstrandum/Demonstrandum/Bridge/Ownership.lean)
classifies a public request as a private sample or a request charged to
exactly one service. [`Assembly.player_run`](../demonstrandum/Demonstrandum/Bridge/Services.lean)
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

The example uses written linked code and classical, typed oracle access.
The entries take a byte tag but the oracle input omits it. The example uses
no serialization, deployed hash, quantum queries, setup or reduction.
A new deployment must justify the transcript, challenge distribution and
any extra error. These proofs do not establish post-quantum security or
cover a native implementation. The [decision results](composing-code.md#reading-a-decision)
for generated programs are separate.
