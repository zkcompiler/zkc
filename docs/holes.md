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

A deployment gives each kind of oracle message a commitment, and the reader of such deployments
gives the verifier and the prover as two wrappers of the line in hand around the generated
programs. That the verifier accepts every proof that the prover writes of a claim and a witness is
stated once, for every commitment whose programs are a prover of the theory that its rules accept
(`accepts_of_inHand`). The goal of completeness of a scheme whose generated programs are the two
wrappers follows from it with no error, by a theorem that rests on no hole
(`Demonstrandum.Opening.ServiceTable.complete_of_accepts`). The goal of completeness of
`QuodSchemes.OpenedEntry` is that at the binary hash tree, so it rests on the hole.

What the statement is about is proved. The meanings of the two wrappers in hand are the stage under
the handler that checks the commitments, read by the line's reader (`verifierInHand_process`), and
the line's sender at the speaking group under the handler that commits (`senderInHand_process`).
The verifier accepts at most as often as the theory accepts the proof on the line
(`reads_of_inHand`), which is what the goal of soundness of a scheme takes, so that goal rests on
no hole. The commit, the check of a path and the siblings of a position of the binary hash tree are
those of the theory's tree (`treeCommit_law`, `treeCheck_law`, `treePresent_law`).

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
| `wrapper.accepts` | `accepts_of_inHand` | `library/QuodLibrary/Transport/Opening/Accepts.lean` | that at a table of services, the line's hash and the hashes of the kinds, every outcome of the honest run of the verifier in hand and the sender in hand, from every two caches, is an acceptance, under the premises of the laws of the two wrappers (`verifierInHand_process`, `senderInHand_process`) and these: the services of the table are none of the interaction's operations; the rules read a payload as the interpretation does; an occurrence, an answer with its evidence, is read back from the chunk that is written of it, the formats accept nothing but what they write, and the line can say a commitment and an occurrence at every label (`Demonstrandum.Opening.Grounds.Said`); the kinds have a prover of the theory whose openings their rules accept (`Demonstrandum.Opening.Opens`) and which their programs are at every table (`Demonstrandum.Opening.Commits`); the programs of the kinds declare no sample; the test of an occurrence decides at every table what the rules check (`Demonstrandum.Opening.Separate`); the two programs in hand are checked code, the verifier performs what the table serves and nothing else, and the sender that and samples; at the claim and the witness, at every table, every choice of the coins and every tape of the speaker's samples, the speaking group's program at names ends the hearing of the stage, the oracle messages in the clear, at a transcript that the ideal decision gives a value at; and a slot of the line gives each coin that the hearing draws. The prover of the theory has no randomness of its own, so a commitment that draws a salt is outside the statement. Owed: at a table that extends the two caches and a tape that gives the samples (`Demonstrandum.Model.run_resolved`), the sender is the line's sender at the speaking group at that tape, under the handler that commits; on the wire that group is the prover of the theory speaking at names, by the equation of the speaker (`committing_speaker`) and the equivalence of the decision (`committing_decision_table`), read from the theory to the code; that speaking ends the compiled hearing at a transcript that the compiled decision gives a value at (`speaking_ends`), so the sender ends with a proof; and the verifier, the stage under the handler that checks, hears that wire from the proof (`checked_hearer`) and decides as the compiled decision does (`checked_decision`) |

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
