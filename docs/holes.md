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
passes only while the table below is empty. The continuous integration runs this source check
and builds no Lean, so a build, that test and the sandboxed check are run by whoever changes
the libraries.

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

An audit also reports what each hole states, with `#hole_statements`: a digest of the
statement, and a digest of the statement together with every declaration of this package that it
is stated over, through any chain of them. Each is SHA-256 of the terms written with every
numeral, string and name in full, and of each declaration's name, what it is and its universe
parameters in order: a definition with its body, a theorem with what it states and not its proof.
A pull request that restates a hole changes the first digest, and one that changes a declaration
under a hole's statement changes the second, so each has a line of the audit in its diff.

A hole that is stated over a definition whose body the audit does not see has no digest: the
command refuses it and names the definition. The audit then opens the module of the definition with
`import all`, and `scripts/check_layers.py` lists what it opens. So a change of the body of any
definition of this package that is under a hole's statement shows. Of an opaque definition no module
sees the body, so a hole that is stated over one is refused in every audit.

What a term names of the toolchain's `Init` and `Std` and of the packages `Batteries`, `Mathlib`,
`Cslib`, `PolyFun`, `ToMathlib` and `VCVio` is in a digest by name alone, so a change of what such a
name stands for does not show. The toolchain file and the manifest fix it. A hole that is stated
over a declaration of any other library, `Lean` among them, is refused.

A new name does show: where a declaration or a universe parameter is renamed the digest changes,
though the statement may say what it said. The digests say that a statement changed and not whether
it still says what is wanted: that is read at the declaration.

## The holes

The table is the one place that says which declarations are open, and what each owes; the
audits report which declarations rest on them. What comes before it says how the results near
the rows stand.

The law of a provider's code at the prover and the verifier that its reader gives is stated
once for every commitment over a hash, at the commitment's shares of the verifier's side and of
the prover (`providerProverLaw`). At the tree provider (`treeProverLaw`) it is that law at the
tree's two shares, so it rests on what they rest on. The goal of completeness at the provider of
a commitment over a hash with no error (`hashedComplete`) takes the law as a hypothesis. The law
says nothing of the state that a run leaves or of the cells of the line that it asks; the tests'
runs show them.

The law of a provider's code at the verifier that the reader gives over a commitment's code is
proved (`providerCodeLaw`), once for every commitment that supplies its
share (the binary hash tree's share is proved): its hearing of wire messages reads the hearing
of the interaction compiled by the commitment's provider by position and one to one, and the
verifier's run accepts exactly as often as the compiled interaction is accepted over the
hearing of wire messages and the line at its root, one direction of which is the comparison
that the entry at two services takes; the entry of that verifier (`providerEntry`) and the tree's transfer from it
to the committed game of the provider (`treeTransfer`) take the law as a hypothesis and rest on
no hole.

That the program of the speaking group of the repeated
round passes its hearer and decision with no error, at every count of rounds and top value, is
proved (`speaker_passes`), from the bound of its prover against
the rounds heard in turn, and rests on no hole. That a block of slots is within the bias of a slot to the
power of the capacity of uniform coins is proved (`slotDraw_within`), and so is the bias of a slot
of bytes, whose coin is the residue of its bytes (`slotCoin_within`); the goal of soundness of
a scheme deployed over the line and its goal of completeness rest on none of these.

That no path of the meaning of code that the check of totality admits ends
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
breaks no commitment.

That the live program of a group of roles means what the group's local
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
| `provider.prover` | `providerProverLaw` | `library/QuodLibrary/Provider/Prover/Law.lean` | that at a view whose first service is the line's hash at the deployment's sizes, supplied by the line's unit, and whose second is the commitment's hash, at a commitment's programs with its share of the verifier's side and its share of the prover at the kind's label, at the verifier that the reader gives, checked and unable to stop, and its prover of a speaking group that takes the claim and one witness, where the stage's interaction at names hears at most as many commitments as the commitment and the receipt keep handles, the formats at the profile accept only what they write and read back a commitment and an opening of code that they write (a condition of its own: at the tree with a format of the item that reads back only where nothing follows, every other condition holds and the honest run refuses), and the prover in hand is checked code (a condition of its own: the wrapper around a checked speaking group that sends a payload of another kind is not checked code; the law of acceptance holds at that case too, so the condition has no control; the generated prover of a covered goal of completeness is checked code), at a claim and a witness where the speaking group's program at the wire at names, whenever it returns against a chooser of coins with a path that ends the hearing at leaf payloads, gives first the view of the transcript at which it ends, every outcome of the honest run of the two from a pair of caches has a table of seeds and a function of the commitment's hash at which, the program's transcript at payloads compiling (which asks nothing of the commitments: two payloads committed may have one commitment), where the compiled prover of that program (the program with each vector committed through the commitment's opener, then the openings of the queries that the decision asks at the view given) returns against the line's chooser at the cells of the line at the root with a path that ends the compiled hearing, the outcome accepts where the slots draw every coin of the path and the compiled interaction accepts its end (the law of acceptance, `QuodLibrary.Provider.ProverAccepts`; it says nothing of the state that the run leaves or of the cells of the line). Owed, once for every commitment, from the two shares: the line's sender around the speaking group's program under the commitment's package says, at a function of the hash that agrees with the later cache, what the compiled prover says under the handler that commits (`keep` and `root` by their laws), draws the coins of the line's slots at the cells of the chunks said, and gives the transcript at which the hearing at payloads ends; the decision under the record reads each vector kept at the handle's name as the theory reads its payload and keeps the positions asked at each name in order, within the bound where the transcript compiles; the opening phase says, of each handle made, what `openAsked` gives, which reads as what the theory's opener says; and the verifier's run hears what the prover said, draws the same coins at the same cells, and accepts where the compiled interaction accepts, by the equation of the law of the provider's code read at functions of the two hashes |
| `tree.keep` | `treeKeep_law` | `library/QuodLibrary/Tree/Prover/Share.lean` | that at the premises of the tree's share of the verifier's side, under a handler that answers each query of the tree's hash, asked as the unit's operation of a leaf or of a node, as a function of the hash answers it, `keep` at a vector gives a value kept whose commitment (`treeRooted`) and reading as a tree by position (`treeKept`) are the root and the tree that the theory's opener commits to at the vector's leaves at that function. Owed: the run of `keepCode` under the handler, by the rules of the run: the loop over the vector gives at each position below the length the digest of the bytes of the item there, asked as the operation of a leaf; the loop past the length gives the digest at the last position again, asking nothing, and the two appended (`Core.sequenceAppend`) are the leaves of the tree; for each level up to the root, the loop over the pairs of the level below (`levelsCode`, the pairs by `Core.sequenceChunks`) gives at each place the digest of the two children kept at twice the place and the place after it, asked as the operation of a node; and the levels so built, read by position (`fromLevels`), are the tree that the theory's opener builds of the vector's leaves under the function (`Demonstrandum.buildTree`), its root the digest at the place zero of the last level |

## Bodies that stand in

A definition whose body is a value that stands for a part not yet built is not a hole by the
form above, and the table does not list it. One such body makes statements false, not open:

| Declaration | Source | What stands in | What it makes false |
|---|---|---|---|
| `Demonstrandum.property` | `Demonstrandum/Statement/Template.lean` | no template for the keys of the two zero-knowledge properties and of strong unforgeability | the statement of a goal with one of those properties |

Parts that have no declaration yet are not holes and are not listed: the canonical bytes of
descriptions, linked items and schemes; the derivation of readable definitions;
the gate of a release; the printer; goals, deployments and schemes in a text; the generic part that forks an adversary at
a query, whose key a reduction may name (a goal with such a reduction is not covered, and its
statement is false); a decoder of a coin of a sequence and of a tuple from a slot, with the
bias of a slot stated for it (until then the line refuses those coin types, as it refuses a
primitive type whose values the library does not rank, and a scheme whose hearer draws one is
not admitted over the line). Neither is a law that is owed and not yet
stated: the documentation of a module says what the module owes, in its paragraph
`SKELETON`.
