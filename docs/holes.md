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
  look for these in the sources;
- a hole that no audit names in a `#hole_statements` command, and a name in such a command
  that is no hole.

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

An audit also reports what each hole states, with `#hole_statements`: a hash of the
statement, and a hash of the statement together with every declaration of the libraries that
it is stated over, as far as their bodies are exposed. A pull request that restates a hole
changes the first number, and one that changes a definition under a hole's statement changes
the second, so neither passes without a line of the audit in its diff. The numbers say that a
statement changed and not whether it still says what is wanted: that is read at the
declaration.

## The holes

The open holes are these two. One is the law of
a provider's code at the verifier that the reader gives over a commitment's code, stated once
for every commitment that supplies its share (the binary hash tree's share is proved): its
hearing of wire messages reads the hearing of the interaction compiled by the commitment's
provider by position and one to one, and the verifier's run accepts at most as often as the
compiled interaction is accepted over the hearing of wire messages and the line at its root,
the comparison that the entry at two services takes; the route from that verifier to the
committed game of the provider takes the law as a hypothesis and rests on no other hole. One is
the law of
the tree provider's code at the prover and the verifier that its reader gives: an outcome of the
honest run of the two, where the speaking group's program at the wire gives first the view of
the transcript at which it ends,
from a pair of caches, leaves later caches whose new cells of the line start blocks of the path
of the compiled prover against the line's chooser at any completion of those caches, and accepts
wherever the line's slots draw every coin of that path and the compiled interaction accepts it;
the goal of completeness at the tree provider with no error takes the law as a hypothesis and
rests on no other hole;
no goal reads what the law says of the new cells of the line, and the tests' runs are its
evidence. That the program of the speaking group of the repeated
round passes its hearer and decision with no error, at every count of rounds and top value, is
proved (`speaker_passes`), from the bound of its prover against
the rounds heard in turn, and rests on no hole. That a block of slots is within the bias of a slot to the
power of the capacity of uniform coins is proved (`slotDraw_within`), and so is the bias of a slot
of bytes, whose coin is the residue of its bytes (`slotCoin_within`); the goal of soundness of
a scheme deployed over the line and its goal of completeness rest on none of these. That no path of the meaning of code that the check of totality admits ends
with a stop, at any reply, is proved (`meaning_neverStops`), and with it the totality of an
admitted verifier, the totality of the hearer and the reading of the decision of a scheme
deployed over the line. The transfer of the trivial provider, on which the deployed bound of an
interaction with no oracle message and the goal of a verifier on hashed lines rest, is proved
(`Provider.trivial_committed_le`), and so is the law of the sender of the line, the prover that
the line's reader gives: its run is the speaking group's program under the writer of a proof of
the theory (`senderInstance_process`). The transfer of a provider all of whose labels extract,
on which the deployed route of the hash provider of the tests rests, is proved
(`Provider.extracting_committed_le`): one noted play is coupled with the player built for it in
the ideal game (`Provider.extracting_accepted_le`) and with the player built for it in the
provider's game (`Provider.extracting_broken_le`), through cells drawn ahead
(`aheadWorld_read`); at the provider of a commitment package a transfer of the same type is
proved from the package's route. The bound of the game of the provider of a binary hash tree
at one opening, on which its theorem and the deployed routes of the tree provider rest, is
proved (`Provider.tree_bounded`): each draw of the hash breaks what the state of the hash keeps
with at most the increase of a potential, and where the state keeps it a path verified against
a root noted is a path of the vector extracted at the root's log, so the table of the check
breaks no commitment. That the live program of a group of roles means what the group's local
description means is proved (`ResolvedDescription.program_run`), an equation of processes at
every list of naturals and of values, of every description, with no class and no hypothesis on
a count: the code of each step means the run of the step at values that the code's scope ties
to the group's, the check of the code puts the program of each child at the slot of its call,
and typing writes every step of a view over the description's own naturals, so the code, which
is given the address of each role after them, reads each size and type as the run does. The
hearer that the compiler gives is a call of the live program of the public verifiers, so that
it hears as the description does (`hearing_code`) rests on no hole either. That the decision
that projection gives decides as the decision fold of a description is proved (`decision_code`),
at every list of naturals, every claim and every transcript, of every description, with no
class: read as deciding, each asks what the other asks, fails where the other fails and gives
the output that the other gives. The code of each step decides as the fold's step at values that
the code's scope ties to the fold's and a transcript that the scope reads; the projection of a
view gives each arm of a branch as many yielded values as the branch has results and the body
of a loop as many as the loop carries, which is what lets the code pack them into a tuple that
the fold keeps as a list; and the check of the code puts the decision of each child at the slot
of its call.

| Marker | Declaration | Source | What is owed |
|---|---|---|---|
| `provider.law` | `providerCodeLaw` | `library/QuodLibrary/Provider/Share.lean` | that at a view whose first service is the line's hash at the deployment's sizes, supplied by the line's unit, and whose second is a commitment's hash, at a commitment's code and its share at the label of a kind of fixed vectors (the types of a commitment and an opening, their readers, the comparison of two commitments, the operations that ask the hash through the table's port, the law of the check, and the leaf, the reply and the index of an answer), at a claim of data and a stage's hearer that is checked and makes no handle itself, at the verifier that the reader gives over that code, checked, and a line that writes as the tagged line at its root, where what the stage's interaction at names hears at a place is fixed by the values heard before it, it hears at most as many commitments as the receipt keeps handles and the formats accept nothing but what they write: the hearing of wire messages of the hearer under the receipt reads the hearing compiled by the commitment's provider, at any prover's side, by position and one to one, and the run of the verifier, on every tag, claim and proof and from every pair of caches, accepts at most as often as the compiled interaction is accepted over the hearing of wire messages at tagged claims on that line at the drawing of the line's slots. Nothing is asked of whether the verifier's code can stop: a stop is no acceptance. Owed, each generic in the commitment: the reading node by node (the hearer's nodes as in the line's law, a chunk at a place of a plain value read as itself, the receipt's commitment read as the share reads it, the chunk of an opening read as the plain value that the share reads of it, and what the hearing gives read back, where the lemma that the names of the transcript are below the count of the commitments heard, at a hearer that makes no handle, is proved, and its use and the receipt's count being that count are owed); the equation of the wrapper (the run of the provider's verifier is the line's process whose decision is the meaning of the verdict of code); the use of the line's run at a table of two services, which is proved at acceptance for a decision and checks that ask the second service (`QuodLibrary.Provider.tableLine_accepts`); and the commitment's checks against the compiled decision (the share's law of the check at each opening, the answers from the first opening of a commitment at a position by the share's laws and the core's comparison of a natural with a position, the decision asking nothing of the world, and no acceptance where the count, the commitments or the openings of the transcript do not read back) |
| `tree.prover` | `treeProverLaw` | `library/QuodLibrary/Tree/Speaks.lean` | that at a view whose first service is the line's hash at the deployment's sizes, supplied by the line's unit, and whose second is the tree's hash, installed, at the verifier that the tree's reader gives, checked and unable to stop, and its prover of a speaking group that takes the claim and one witness, where the stage's interaction at names hears at most as many commitments as the code keeps handles, the formats at the profile accept only what they write and read an item back, and the chunk of an opening as the prover's code writes it reads back what it writes (a condition of its own: at a format of the item that reads back only where nothing follows, every other condition holds and the honest run refuses), and the prover in hand is checked code (a condition of its own: at a checked speaking group that sends a payload of another kind, every other condition holds and the honest run leaves a stored message that no pair of caches holds; the generated prover of a covered goal of completeness is checked code), at a claim and a witness where the speaking group's program at the wire at names, whenever it returns against a chooser of coins with a path that ends the hearing at leaf payloads, gives first the view of the transcript at which it ends, every outcome of the honest run of the two from a pair of caches leaves later caches at whose every completion by a table of seeds and a function of the tree's hash at which the program's transcript at payloads compiles (so that two payloads committed have two handles there), where the compiled prover of that program (the program with each vector committed through the tree's hash, then the openings of the queries that the decision asks at the view given) returns against the line's chooser at the cells of the line at the root with a path that ends the compiled hearing, every new cell of the line starts a block of that path and the outcome accepts where the slots draw every coin of the path and the compiled interaction accepts its end. Owed: the speaking group's run under the commitment says what the compiled prover says against the line's chooser, asks the line's hash only at the first coin of a block, at the cell of the chunks said before it, and ends at the first coin that the slots do not draw; the decision's run under the record asks what the compiled prover's queries read, and the openings said are the theory's prover's, written as the code writes them; and the hearing under the receipt hears what was said, draws the same coins, asks no cell of the line that the prover did not, and the verdict accepts where the slots draw every coin of the path and the compiled decision accepts, the comparison of the law of the tree's code read the other way |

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
statement is false); a decoder of a primitive coin type, of a sequence and of a tuple from a
slot, with the bias of a slot stated for it (until then the line refuses those coin types, and
a scheme whose hearer draws one is not admitted over the line). Neither is a law that is owed and not yet
stated: the documentation of a module says what the module owes, in its paragraph
`SKELETON`.
