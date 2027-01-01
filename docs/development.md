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
| `docs/` | the guides, with [an index](README.md) of them |
| `scripts/` | the checks and the programs behind the [commands](#commands), each with a text at its head that says what it does, and the list of [known faults](#known-faults) |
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
| `Bridge` | what joins code to the theory, in [folders by what is joined](architecture.md#the-layers-of-demonstrandum) |
| `Source` | the hearing and the acceptance of a description on its source, and the interaction that they give, read as the composition of the theory, the bounds of the hearing, each a fold of the description, and under `Round` the round of a description of one round, read off it, with the theorem that its code is that round; the schemes and the tests import it |
| `Source/Law` | the laws by which a description is read as one joint meaning over the values of all its roles: the whole of each step over one scope (`Whole`), that the steps of a group and of the reader follow it (`Follows`), that the interaction of an export is inside it (`Inside`), what is owed at one claim (`Owes`), the soundness of a whole from the relation after it (`Sound`), and what an author uses of a round (`Round`) |
| `Source/Unsized` | the same laws for values without their lengths, on which [the rules of a text](language.md#the-rules-of-a-text) rest: what a step gives where a description runs (`Site`, `Computed`), a round as typed code (`Round`), evidence of a protocol at relations of typed values (`Relations`), and what the roles that speak pass (`Speaking`) |
| `Publication` (a module, and a folder of the same name) | from the statement of a goal to what is published of an instance, for a scheme with no setup and a goal whose error names no advantage of a solver; and, in the folder, from the games of a goal to that it is published as it is written (`Goal`; what that says is `Statement/Published/Goal`), and from the run of a game to the verdict of an instance (`Verdict`), with what the units of a deployment supply (`Services`), that each of them is installed in what the deployment means (`Installed`), and that a verifier which the deployment carries runs alone and asks what the model answers (`Carried`); the schemes, their tests and those of `Demonstrandum` import them |

Which layer imports which, and why, is said at the head of `scripts/layers.py`, whose rules
`just check-layers` runs: a module that is added takes the layer of its folder, and an import that
the table does not have is refused. What the laws in these folders give an author is on [a page of
its own](proving.md).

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

[The page on the units](units.md) says what the record of a unit is, what closing a deployment asks
of its units, and what a unit supplies for its types.

HashTree supplies the hash of a leaf and of a node as one random function at two ports, beside the
line's hash in one model, each with a class of its own. Separate ports can share an instance, and
each request, including a hit, uses the class of that instance.

### The library `QuodSchemes`

The folders of `QuodSchemes` are the schemes, and [the page on the schemes](schemes.md) says what
each is and what is published of it. `Record` is of no one scheme: what holds of the scheme of every
record that a text gives.

In `Schnorr`, the text `schnorr.quod` says the generation of a key, the signing of a
message, the relation and the extraction of the secret, and `Datum` is the module of its data.
`Spec` states the goal of unforgeability with its reduction to the discrete logarithm, and fixes the
checked scheme and the assembly. The template of unforgeability prepares the goal's game, but the
reduction names a generic part that the theory's registry does not have, so no model covers the goal
and its statement is false; the tests show each of the three.

In `OpenedEntry`, the text `opened_entry.quod` says the scheme, and `Datum` is the module of its
data. `Spec` fixes the checked scheme, the deployment that its goals are stated at, whose purpose
and numbers are those that the text chooses (`chosen`), the library of the transport unit and the
unit of the tree at the key of the kind, the assembly of two services, the line's hash and the
tree's hash, and the statement of a goal at that assembly.

### The native side

[The page on the native side](native-side.md) has the crates of `erat/` and what each does. What a
theorem asks of an instance and what `erat` asks of it stand side by side in
[one table](releases.md#what-a-theorem-asks-of-an-instance-and-what-erat-asks).

### Open declarations

A declaration of a library may be a hole. In that case its body is still open. [The list of
holes](holes.md) names each one and gives the form and the check; no other guide says which
declarations are open.

What has no declaration yet [is listed](architecture.md#what-has-no-code-yet) on the architecture
page.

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
| `just cases` | builds the module that writes the cases of the native side, puts what it writes in `erat/cases/` in the place of the files there, with the examples of [the releases](releases.md) in their folders, and writes the index of all of them. Then it does what `just test-proof-bytes` does. It builds the schemes and no module that pins the digest of a program or of an instance |
| `just test-proof-bytes` | tries `check_proof_bytes.py`, one of [the checks of `just check`](#the-checks-of-just-check): it makes the Python of the page on [the bytes of a proof](proof-bytes.md), its drawings and its names, and the examples of the releases and of the cases wrong in one place at a time, and asks that the check refuses each. It builds nothing |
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
| `just check` | runs the nine checks of [a table](#the-checks-of-just-check) below. They read sources and build nothing |
| `just check-layers` | checks the import layers, that an import uses each pair in their table, private openings, transitive dependencies of the generic goal and the approved statements of the schemes, what the published statements import in public, independence of the two proofs of the opened entry, imports and target roots of the axiom audits, and membership of all modules in the package's default targets |
| `just check-digests` | computes the digests that the theorems of [the releases](releases.md) name again with Python's `hashlib`: through the sequences of bytes in the `items.txt` of a release, each record, each part and each node that a node names. An item missing, changed or left over is refused, and so are releases whose theorems are not those that the audit reports |
| `just modules` | prints every module of the libraries and their tests with the first line of its module text, by folder |
| `just check-sandbox` | builds the default targets, which are the four libraries and their tests, inside the toolchain's sandbox, reads what axioms they rest on, and replays every declaration through the kernel (`lake check`). An axiom beside `propext`, `Quot.sound` and `Classical.choice` is refused before the replay, and so is a hole, so it passes only while no hole is open. A declaration that was added without the kernel's check is refused here, by `just check-published` where a published theorem rests on it, and nowhere else. It takes minutes and needs `bwrap` |
| `just check-published` | builds the modules `Published` and `Released` of the schemes, and replays through the kernel what their theorems rest on, down to Lean's own (`leanexport`, and `lake check` on what it writes). It refuses an axiom beside the three, and a theorem that was added without the kernel's check or rests on one that was. It says nothing of the tests, nor of a declaration that none of these theorems rests on, and it reads the modules as they are built, outside a sandbox: `just check-sandbox` has all three. It takes minutes, a small part of the time of that one, and needs `bwrap` |
| `just check-together` | builds the default targets and has Lean import all their modules into one environment, which `lake check` does before it replays a declaration. It fails where two modules declare one name, but for a theorem that both state alike, which Lean takes for one. It takes seconds after a build |

### The checks of `just check`

These are source checks, and none builds anything. The kernel checks the proofs. They run in this
order, and the last two, which read every Lean source whole, take longer than the others together.

| Script | What it does | In CI |
|---|---|---|
| `.github/scripts/public-tree-guard.sh` | refuses a tracked path that is reserved for what is not public | yes |
| `check_docs.py` | checks document links, fragments and reachability | yes |
| `check_layers.py` | runs what `just check-layers` runs | yes |
| `check_native_cases.py` | compares the Lean definitions that the native cases rest on, and the cases, with [their index](native-side.md#tests-of-the-native-side), asks that the programs of the schemes are among the cases with the digests that are pinned and that a case has each digest that a scheme publishes | no |
| `check_digests.py` | runs what `just check-digests` runs | no |
| `check_proof_bytes.py` | runs the rules for [the bytes of a proof](proof-bytes.md) on the examples of [the releases](releases.md) and of the cases | no |
| `check_texts.py` | compares the SHA-256 of each text with the one in the module of its data, asks that a test compares the two, and asks for a theorem [of one form](language.md#what-a-text-says), in which the code means what the text says | no |
| `check_lean_hygiene.py` | checks tracked and trackable Lean sources for logging commands, for the 1,000-line limit, which does not hold of the modules that `just data` writes, and for a public name that two modules declare | yes |
| `check_holes.py` | compares holes with [the list](holes.md), and checks for unlisted compile-time code in libraries | yes |

The scripts that read Lean or the releases also try their own rules in each run, on cases of their
own or on damaged copies of what they read. `check_proof_bytes.py` does not: after a change of it,
or of the Python and the drawings on its page, `just check` shows that the page and the examples
agree, and not that a page or an example that is wrong would be refused. `just test-proof-bytes`
shows that, in more time than all nine take, and `just cases` does so on the examples that it
writes.

### The lines under a published theorem

`just count-lines` prints a table with a row for each theorem that publishes a goal of a scheme: how
many lines of `QuodSchemes` it rests on, beside those of the text. The theorems are the ones that
[`just path`](language.md#from-a-text-to-a-verdict-and-its-theorems) looks through, so a scheme that
is published has its rows with no change of this command. Each says a goal as the text writes it.
The theorem of the same goal at the digest of an instance, which a release lists, has no row.

What a theorem rests on and which lines are counted is said at the head of the command's module,
[`CountLines`](../schemes/QuodSchemesTests/Support/CountLines.lean).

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

What a reader is led to is said at the head of the command's module,
[`CountLinesToRead`](../schemes/QuodSchemesTests/Support/CountLinesToRead.lean).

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

## When a meaning changes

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
the unit and is [given out](releases.md#when-a-release-is-given-out): from then on a change that
gives the unit another meaning takes another version of the unit. A change before that, and one that
says the same in other words, takes the new digest in the record under the same version, and moves
the digests of the instances that use the unit. Each unit is at version 1.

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
whoever moves the digest says in the pull request which it is. The index of the [cases of the native
side](native-side.md#tests-of-the-native-side) holds the digest too, so `just cases` writes them
again.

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

`DemonstrandumTests.Axioms` asks the kernel what every theorem and definition of the compiler and
formal library rests on, and lists the ones that rest on a [hole](holes.md): a pull request that
fills a hole, or that states a theorem over one, changes that list. It asks every declaration that a
module of the libraries gives its importers, a part that Lean generated among them; a private
declaration is known through what is over it, and by the sandboxed check. It also checks that no
module derives an equation of the interpreter's recursion: a proof rewrites by one step of it
(`Demonstrandum.Semantics.Steps`) and does not unfold it, and the same of the cost of code
(`Demonstrandum.Semantics.Cost`); and that no name is declared by two modules of the libraries.
`QuodLibraryTests.Axioms` checks the unit declarations and interpretations.
`QuodSchemesTests.Axioms` covers all modules of the schemes. Two of its audits ask of every
published theorem which programs it is stated over, so whoever publishes a scheme is asked the same.
The first reports, by their names, the programs that the theorems share with what the provers of the
library are made of (`#published_shared_programs`, `QuodLibrary.provers`). What a prover runs of a
commitment is of that, as what makes the prover of a transport is. A verifier runs each program of
the report, and whoever adds a name to it answers for the same. The second lists the places at which
a program can stand under the theorems, by the fields of the types that they are stated over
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

The workflow `Check` runs the checks of `just check` that [their table](#the-checks-of-just-check)
names for it. It runs on a self-hosted runner for a pull request into `main` or `next` and for a
push to either, builds nothing and runs no native test. Run the affected libraries and tests
locally, `just check` for every change, and `just test-native` for a change of the canonical bytes,
of the meaning of code, of a unit's functions or of `erat/`. A change to shared semantics should
include all four test suites and, when the sandbox is available and the hole list is empty,
`just check-sandbox`. A change of a published statement should include `just check-published`.
Report the checks and any missing validation in the pull request. The build audits recorded axioms.
The sandbox check also replays declarations through the kernel.
