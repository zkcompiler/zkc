# Holes

The branch `next` is built top-down: the data types, the signatures that cross a part and the
statements that other parts use come first, and compile together, before the bodies behind
them are written. A body that is still open is a *hole*: a declaration whose body is `sorry`.
This page lists every hole. A list with no row says that no declared body is open. It does
not say that the rebuild is complete: a part with no declaration yet is not a hole, and a law
that is owed and not yet stated is named in the documentation of its module.

## The form of a hole

```lean
set_option warn.sorry false in
/-- What the declaration is.

HOLE(<name>): what is owed. -/
def <declaration> ... := sorry
```

The option covers that one declaration, the marker is in its documentation comment, and the
declaration starts in the first column. A definition that is a hole is not exposed
(`@[no_expose]`) where another module could otherwise unfold it, since any two uses of an
open body would then be equal by definition.

## What is checked

`just check` runs `scripts/check_holes.py`, which builds nothing and refuses:

- a `sorry` outside a hole, and `sorryAx` or `admit` anywhere;
- the option `warn.sorry` set in any other way, or in a Lake file;
- a hole that holds no `sorry`, and a marker outside the comment of a hole;
- an `axiom`, and any option of the group `debug`, one of which turns the kernel's check
  off, set as an option or written as a name;
- a name written between `«` and `»`, inside which a refused word would not be seen;
- what the kernel does not check, or what has no body: `opaque`, `partial`, `unsafe`,
  `implemented_by`, `extern`, `native_decide`, `+native`, `native := ` and
  `addDeclWithoutChecking`;
- in a source of a library, code that runs when the module is compiled (a macro, an
  elaborator, a notation, anything `meta`), outside the sources that the script lists;
- a second declaration, or `#guard_msgs`, inside a hole;
- a hole that is a definition inside an exposed section without `@[no_expose]`;
- a difference between the holes of the sources and the table below;
- a library module missing from the direct imports of its axiom audit, or a library root
  missing from the audit's `#rests_on_holes` commands. Both the hole and layer checks
  look for these in the sources.

So a new hole is a new row in a pull request, and a pull request that fills a hole removes
its row, its option and its marker.

The script reads the text of the sources, so it is a first layer and not a guarantee: a
way around the kernel that it does not name passes it. What the kernel accepted is known
only from a build, and the axiom audits report the axioms that the
elaborator recorded, which a declaration added with the kernel's check turned off does not
have. Such a declaration is refused by `just check-sandbox`, which replays every declaration
of the libraries and of their tests through the kernel; that check also refuses a hole, so it
passes only while the table below is empty. The continuous integration runs `just check` and
builds no Lean, so a build, that test and the sandboxed check are run by whoever changes the
libraries.

## What a hole means for a theorem

A theorem that reaches a hole is not a result: Lean reports the axiom `sorryAx` among the
axioms of that theorem. A statement about code is published only when its axioms are the
three of the [contribution guide](../.github/CONTRIBUTING.md#change-requirements), so a hole
blocks exactly the statements that depend on it.

`DemonstrandumTests.Axioms` imports every module of `Quod` and `Demonstrandum`.
`QuodLibraryTests.Axioms` and `QuodSchemesTests.Axioms` do the same for the units
and schemes respectively. Each audit checks the exported theorems and definitions
of its modules regardless of namespace. It refuses axioms beyond the three above
and lists any declarations that depend on a hole. A pull request that fills a
hole changes that list.

## The holes

Twelve holes are open. Three are about projection on the class: that it gives every program,
and the two statements that tie the folds of a description to the code that projection gives,
the hearing of the hearer and the decision. Two are about the coins of a block drawn from the
slots of one seed. One is the
bound of the game of the provider of a binary hash tree at one opening, on which its theorem
and the deployed routes of the tree provider of the tests rest. One is the step of an
operation of the primitive's service at a table of two services, the line's hash and the hash of
a provider's primitive; the entry at that table rests on it and is proved from it otherwise:
from the game of soundness of a verifier whose run does not reject at most as often as an
interaction compiled by the provider is accepted, replayed on a line of wire messages, to the
non-interactive game of that interaction over the hearing of wire messages. Only the advantage
rests on it: that the built player keeps to the budget is proved on no hole. One is the law of
the tree provider's code at the verifier that its reader gives: its hearing of wire messages
reads the hearing of the interaction compiled by the tree provider by position and one to one,
and the verifier's run does not reject at most as often as the compiled interaction is accepted
over the hearing of wire messages and the line at its root, the comparison that the entry at
two services takes; the route from that verifier to the committed game of the tree provider
takes the law as a hypothesis and rests, through the entry, on the step above. One is the law of
the tree provider's code at the prover and the verifier that its reader gives: an outcome of the
honest run of the two at a related claim, with a speaking group tied to a prover at leaf payloads,
from a pair of caches, leaves later caches whose new cells of the line start blocks of the path
of the compiled prover against the line's chooser at any completion of those caches, and accepts
wherever the line's slots draw every coin of that path and the compiled interaction accepts it;
the goal of completeness at the tree provider with no error takes the law as a hypothesis and
rests, through the search game at a table of two services that no player wins, on the step above;
the goal where a slot can miss a coin is not stated, so no theorem reads yet what the law says of
the new cells of the line, and the tests' rejected runs are its evidence. One is about
totality: that no path of the meaning of code that the check of totality admits ends with a
stop, at any reply; a run under the model's world is one way of replying, so the totality of an
admitted verifier rests on it, and so do the totality of the hearer and the reading of the
decision of a scheme deployed over the line. One is the tie of the program of
the speaking group of the repeated round, at a count of rounds and a top value of a challenge
that are variables, to the prover of the scheme's record of completeness, on which its goal of
completeness rests; at naturals that are numbers the tests prove it. One is the bound of a
search game of a table whose referee, the verdict of a run at the world, wins only where the run
leaves a missing seed and at most a number of new cells; the goal of completeness of a scheme
deployed over the line where a slot can miss a coin rests on it, and so does the goal of
completeness of the repeated round. The goal of soundness of a scheme deployed over the line
rests on the draw of a block of slots; its goal of completeness where no slot misses a coin rests
on none of these. The transfer of the trivial provider, on which the deployed bound of an
interaction with no oracle message and the goal of a verifier on hashed lines rest, is proved
(`Provider.trivial_committed_le`), and so is the law of the sender of the line, the prover that
the line's reader gives: its run is the speaking group's program under the writer of a proof of
the theory (`senderInstance_process`). The transfer of a provider all of whose labels extract,
on which the deployed route of the hash provider of the tests rests, is proved
(`Provider.extracting_committed_le`): one noted play is coupled with the player built for it in
the ideal game (`Provider.extracting_accepted_le`) and with the player built for it in the
provider's game (`Provider.extracting_broken_le`), through cells drawn ahead
(`aheadWorld_read`); at the provider of a commitment package a transfer of the same type is
proved from the package's route.

| Marker | Declaration | Source | What is owed |
|---|---|---|---|
| `slots.within` | `slotDraw_within` | `demonstrandum/Demonstrandum/Theory/Transport/Slots.lean` | that a block of slots is within the bias of a slot to the power of the capacity of uniform coins: an induction over the block, with the uniform seed split at its first slot |
| `provider.tree` | `Provider.tree_bounded` | `demonstrandum/Demonstrandum/Theory/Provider/Tree.lean` | that the game of the provider of a binary hash tree at one opening, under the hash drawn as it is asked, with the depth bounded at each label that is opened, is bounded by its loss: the potential argument of the binding of a commitment package over the state of the hash, with the invariant `TreeKept` and the potential `treePotential`; a query drawn afresh keeps the invariant unless its digest is one of the log, a child of a node hashed before or a root noted, and where it holds every query of a path verified against a root is in the root's log, so the leaf answered is the leaf extracted |
| `provider.entry` | `hash_step` | `demonstrandum/Demonstrandum/Bridge/ProviderEntry.lean` | that an operation of the primitive's service, which the line's service does not provide, answered by the built player's handler in the world of the primitive's random function beside the line's table, and then the caches carried to the model's state, is the model's step from the carried state: as the step of the line's service at a table of one service, at the second service's place in the installation (`Assembly.service_step`), whose port answers as the random function of the primitive at the cache of its place, where the handler asks the primitive at the port's projection of the operation and leaves the line's table as it was |
| `tree.law` | `treeCodeLaw` | `library/QuodLibrary/Tree/Compiled.lean` | that at a view whose first service is the line's hash at the deployment's sizes, supplied by the line's unit, and whose second is the tree's hash, installed, at a claim of data and a stage's hearer that is checked and makes no handle itself, at the verifier that the tree's reader gives, checked and unable to stop, and a line that writes as the tagged line at its root, where what the stage's interaction at names hears at a place is fixed by the values heard before it, it hears at most as many commitments as the receipt keeps handles, the formats accept nothing but what they write and the format of an item reads back what it writes: the hearing of wire messages of the hearer under the receipt reads the hearing compiled by the tree provider by position and one to one, and the run of the verifier, on every tag, claim and proof and from every pair of caches, does not reject at most as often as the compiled interaction is accepted over the hearing of wire messages at tagged claims on that line at the drawing of the line's slots. Owed: the reading node by node (the hearer's nodes as in the line's law, a chunk at a place of a plain value read as itself, the receipt's root read as the commitment of the place's label, the chunk of an opening read as the chunk of the opening that its value reads as, and what the hearing gives read back, where the lemma that the names of the transcript are below the count of the commitments heard, at a hearer that makes no handle, is proved, and its use and the receipt's count being that count are owed); the equation of the wrapper (the run of the provider's verifier is the line's process whose decision is the meaning of the verdict of code); the line's comparison at a decision that asks the tree's hash, at the state of the two caches; and the tree's checks against the compiled decision (the law of the check of a path at each opening, the answers from the first opening of a root at a position, the decision asking nothing of the world, and a rejection where the count, the roots or the openings of the transcript do not read back) |
| `tree.prover` | `treeProverLaw` | `library/QuodLibrary/Tree/Speaks.lean` | that at a view whose first service is the line's hash at the deployment's sizes, supplied by the line's unit, and whose second is the tree's hash, installed, at the verifier that the tree's reader gives, checked and unable to stop, and its prover of a speaking group that takes the claim and one witness, where the stage's interaction at names hears at most as many commitments as the code keeps handles and the formats at the profile accept only what they write and read an item back, every outcome of the honest run of the two from a pair of caches, with a speaking group tied to a prover at leaf payloads, leaves later caches at whose every completion by a table of seeds and a function of the tree's hash: the speaking group's run under the commitment says what the compiled prover says against the line's chooser at the cells of the line at the root, asks the line's hash only at the first coin of a block, at the cell of the chunks said before it, so that every new cell of the line starts a block of the compiled prover's path, and ends at the first coin that the slots do not draw; the decision's run under the record asks what the compiled prover's queries read, and the openings said are the theory's prover's, written as the code writes them; and the hearing under the receipt hears what was said, draws the same coins, asks no cell of the line that the prover did not, and the verdict accepts where the slots draw every coin of the path and the compiled decision accepts, the comparison of the law of the tree's code read the other way |
| `completeness.missing` | `search_missing` | `demonstrandum/Demonstrandum/Bridge/Completeness.lean` | that a search game of a table whose referee is the verdict of a run at the world, and wins only where the run leaves a cache that holds a missing seed and at most `extra` cells that the player did not ask, is won by a player within a budget with at most the queries of the random function that the budget allows and `extra`, times the chance of a missing seed: the game is the table's search (`OracleTable.advantage`), whose player asks at most that many cells (`OracleTable.within_budget`), and a potential of the chance times the cells drawn afresh over the player's run and the referee's bounds the chance of a missing seed with at most that many cells (`OracleComp.prEvent_bind_and_le_of_potential`); a referee that asks one fresh cell and wins at a missing seed attains the bound with one cell and is above it with none, and a referee that writes a missing seed into the cache is above it, which shows that the count and the run are needed (`demonstrandum/DemonstrandumTests/Bridge/Missing.lean`) |
| `slot.bias` | `slotCoin_within` | `demonstrandum/Demonstrandum/Bridge/Transport.lean` | that a slot of uniform bytes is within the ratio one of a uniform coin at every coin type of a vocabulary with no primitive coin type: an induction over the coin type |
| `source.coverage` | `coverage` | `demonstrandum/Demonstrandum/Source/Supported.lean` | on the class, projection gives a live program for every group of roles, the decision and the hearer: an induction over the layout, that each fold of code succeeds where typing and the erasure do |
| `source.hearing` | `hearing_code` | `demonstrandum/Demonstrandum/Source/Ties.lean` | on the class, at naturals of the signature's count, the hearer's code read as a hearing is the fold of the hearer, at every reader: an induction over the hearer from the step lemmas of the tie |
| `source.decision` | `decision_code` | `demonstrandum/Demonstrandum/Source/Ties.lean` | at naturals of the signature's count, the decision's code and the fold of the decision of the verifier's view decide alike on every claim and transcript: an induction over the view from the step lemmas of the tie |
| `total.stopFree` | `meaning_neverStops` | `demonstrandum/Demonstrandum/Semantics/Checked/Stops.lean` | that no path of the meaning of checked code that the check of totality admits, at naturals of its count and values that read at its parameters, ends with a stop, at every reply: an induction over the code on the pattern of the law of checked code (`meaning_safe`), where an exit, a function and a natural stop only where the check refuses them, and an operation, a branch, a loop, a search, a call and a package stop only where the code that they reach does; that no run under a world ends with a stop follows (`Model.runs_no_stop`) |
| `repeated.speaks` | `speaker_ties` | `schemes/QuodSchemes/RepeatedRound/Completeness.lean` | that the program that projection gives of the speaking group of the repeated round, at every count of rounds, every top value of a challenge and the addresses of its two roles, run against a chooser of coins, says the path of the honest run of the hearer with the prover of the protocol's record of completeness composed from its blocks (`repeatedComplete`, the round's prover in the round's frame at each round of the loop): at each round the prover's value below the size said and one coin below the size heard; an induction over the rounds with the steps of the interpreter at the loop, on the pattern of the hearer's tie to the fold of its hearer |

## Bodies that stand in

A definition whose body is a value that stands for a part not yet built is not a hole by the
form above, and the table does not list it. One such body makes statements false, not open:

| Declaration | Source | What stands in | What it makes false |
|---|---|---|---|
| `Demonstrandum.property` | `Demonstrandum/Statement/Template.lean` | no template for the keys of the two zero-knowledge properties and of strong unforgeability | the statement of a goal with one of those properties |

Parts that have no declaration yet are not holes and are not listed: the canonical bytes of
descriptions, linked items and schemes; the derivation of readable definitions;
the gate of a release; the printer; the frontend; the generic part that forks an adversary at
a query, whose key a reduction may name (a goal with such a reduction is not covered, and its
statement is false); a decoder of a primitive coin type at a width that the deployment's format
names, with the bias of a slot stated for it (until then the line refuses every primitive coin
type, and a scheme whose hearer draws one is not admitted over the line). Neither is a law that is owed and not yet
stated: the documentation of a module says what the module owes, in its paragraph
`SKELETON`.
