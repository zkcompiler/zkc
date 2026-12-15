# Development

Transport supplies the line of a verifier that hears its proof in chunks.

| Module | Content |
|---|---|
| `QuodLibrary.Transport.Datum` | the declarations of the unit, a seed type of fixed width and capacity, the hash of the line, the package of the line (`receive` reads the next chunk as exactly one value of its type and appends its frame to the line; `coin` closes a block with one hash of the line and reads the coin from the next slot of the seed), and the wrapper at a root that guards the proof, starts the line with the frame of the root and the frame of the input of the tag, the naturals of the instance and the claim, runs the hearing program under the package, refuses unread bytes and gives what it heard to the decision; the naturals reach the input through a filler of the wrapper that writes the frame of each; every failure is a rejection; and the sender, of a tag, a claim and a witness, which starts the line with the wrapper's own statements, runs the speaking group's program under the package of the sender (`send` appends the frame of the value's chunk to the bytes said and to the line and closes the block; `getCoin` is the line package's `coin`) and gives the bytes said |
| `QuodLibrary.Transport.Wrapper` | what a statement over the line reads of the unit beyond its meanings, in a module of its own that imports the writer of canonical bytes of code and nothing of the laws, the theory or the bridges: the root of a deployment computed from what the wrapper links (the version, the canonical bytes of the wrapper in hand with no root, the profile, the sizes, no setup and the purpose, each framed), the wrapper at that root, the deployment over the line as data, and the reader of the line at a width and a capacity of the seed, which reads that deployment into the wrapper, gives the sender at the same root around the speaking group's program of the claim and one witness, and supports the coin types whose bytes fit a slot |
| `QuodLibrary.Transport.Spec` | the meanings of the unit's functions (the guard reads chunks by length, the slot of a seed, the concatenation and the equality of bytes), the hash as a random function from the bytes of the line to a seed, and the unit's record, which supplies the reader of the line |
| `QuodLibrary.Transport.Entry` | the root of a deployment is the root of the public specification of the theory (`Demonstrandum.Public.root`) with the same fields; two purposes give two roots, and two decisions give two roots |
| `QuodLibrary.Transport.Law` | what an installation of the unit gives the package; the law of the line package with the reader of the line as its theory, from the steps of `receive` and `coin`; and the wrapper's equation, an equation of processes with no hypothesis on the hearing program or the decision, proved from the law of the package, with its run under a world and its projection with the parsed path |
| `QuodLibrary.Transport.Sender` | the law of the sender in hand, in the form of the wrapper's equation with the writer of a proof of the bridge as its theory: the writer simulates the package of the sender, from the steps of `send` and `getCoin` (whose body is the line package's `coin`), and the steps of the sender's body up to the run of its package |
| `QuodLibrary.Transport.Line` | the table of the line and what its installation gives (the installation of the package, the meanings of the unit's functions in a valid library, the guard as the parse of frames, and the world's answer to a cell as the random function at the cell's bytes), the acceptance of the line of the tag and the claim at the naturals of the run proved from the wrapper's equation, and the goal of soundness of a scheme deployed over the line, at the registry of deployments of that table's assembly, from a round-by-round record of its two programs heard over universal values, with a decision that asks nothing. Owed and not a hole: a decoder of a primitive coin type at a width that the deployment's format names, with the bias of a slot stated for it; until then the line refuses every primitive coin type |
| `QuodLibrary.Transport.Complete` | the goal of completeness of a scheme deployed over the line, with no error where a slot never misses a coin, at the registry of deployments of the table of the line, from a record of perfect completeness of its two programs heard over universal values and the tie of its speaking group's program to the record's prover: the two sides of the line at a table of answers of the hash (the speaking group's program under the writer, and the wrapper's theory side on the proof that it writes), which return a value at a related claim at every table where the line's coins are the table's draws, and the honest run at a model, every outcome of which leaves a cache and has the verdict of the two sides at every table that agrees with it; a run at a related claim that does not accept leaves a missing seed, so with Boolean coins, or any coin that every slot decodes, the line adds no error. A record with a positive error is not carried over the line: a player that asks the hash learns the coins before it chooses the witness |
| `QuodLibrary.Transport.Missing` | the goal of completeness of a scheme deployed over the line where a slot can miss a coin: where the hearing allows at most a number of blocks, a run at a related claim that does not accept leaves a missing seed and at most that many new cells, the cells of the starts of the blocks that the writer opened, so the goal's error is the queries of the hash that the budget allows and the blocks, times the chance of a missing seed, over the bound of a search game whose referee wins only at a missing seed (owed) |

Tree supplies the hash of a binary tree, the check of a path against a root, and the provider of
a binary hash tree as code, with the reader of its deployments over the line.

| Module | Content |
|---|---|
| `QuodLibrary.Tree.Datum` | the declarations of the unit: a digest of a width of bytes, the hash of a leaf at its bytes and the hash of a node at its two children as two operations, whether a position is below two to a depth, the bit of a position at a level, the equality of digests and whether a position opened is the position asked; an opening as one value (the position, the leaf and the siblings from the leaf up); the check of a path against a root as code, at a depth and a type of leaf, which writes the leaf in the format of a profile, climbs one level a round and asks nothing where the position is outside; the kinds that the provider serves, those of fixed vectors (no static parameter, a sequence of a fixed length of items of the answer type, which name no position, read by `sequence.item`), with the depth of the tree of a length; and the provider as code at a kind, at most a number of handles and a number of openings of each: its state (the count of the handles made, their roots and their openings), the receipt, which hears a root through the line's `receive`, names the handle by the count and is the one package that makes handles, and past the bound hears the root and rejects, so that it hears at every count, the answers, which answer a query from the openings of the first handle with the root of the handle asked that holds the position and reject where none does, the hearing that runs a stage's hearer under the receipt and then hears the openings of each handle, the decision that runs a stage's decision under the answers, the wrapper that runs the line's verifier around those two and then checks each opening against its root with the check of a path, and the verdict after the hearing, the decision under the answers and the same checks, as the wrapper has them after the line |
| `QuodLibrary.Tree.Prover.Datum` | the prover of the tree provider in code: a commitment that hashes a vector's tree, says its root through the line and replies the handle that the count of handles names, as the receipt does; a record that answers the kind's query from the vectors kept and keeps, at each handle, the first positions asked at a handle of its root; and the prover, which runs the speaking group's program under the commitment, the stage's decision on the transcript that it gives under the record, and says the openings of each handle made, at the positions recorded and then zero, at the type that the verifier hears |
| `QuodLibrary.Tree.Wrapper` | what a statement over the tree provider reads of the unit beyond its meanings, in a module of its own that imports the line's reader and nothing of the laws, the theory or the bridges: the deployment over the line with the tree provider chosen for a kind, the receipt and the answers at a kind, the hearing under a receipt, the decision under the answers and the verdict after the hearing, the verifier in hand of such a deployment (the line's verifier, from the line's reader, around the hearing under the receipt and the decision under the answers, inside the wrapper of the provider with the check of a path), and the reader of such deployments at the line's sizes, the width of a digest and the bounds of the handles and the openings, which serves the kinds of fixed vectors, decodes as the line and gives the prover in hand: the line's sender, from the verifier's root, around the prover of the provider |
| `QuodLibrary.Tree.Spec` | the meanings of the unit's functions, the unit's record, with or without the reader of the tree provider's deployments, and the two hashes as one random function from the bytes of a leaf or two digests to a digest, at two ports of one service |
| `QuodLibrary.Tree.Law` | the theory's hash of a tree answered by the unit's two operations, and the law of the check of a path at an installation of the unit, which a valid library that holds the unit gives: where the position is below two to the depth, the theory's path from the bytes of the leaf and the siblings reversed, compared with the root, and otherwise false with nothing asked; proved, by the theory's path as a climb from the leaf and a loop whose every round climbs one level as that climb |
| `QuodLibrary.Tree.Compiled` | the tree provider of the theory at chunks (a plain value is a chunk, as on the line; a leaf is the format of an item at the profile, a commitment a digest; an opening is written as a chunk one to one, by an encoding of the opening as a natural, and read back; the code's value of an opening read as the theory's opening; a label's tree at the depth of its sequence, a leaf answered by the item that its bytes are the format of); the interaction at names of a hearer and a decision of code, which hears chunks and reads each at the type of its node, and a commitment as a handle of its label; what the hearing under the receipt gives read back as a transcript of the compiled interaction (nothing where a handle of the transcript names no handle made, or a value is no opening), and the theorem that the transcript of a stage whose hearer is checked and makes no handle itself, at a claim of data, holds only handles issued on the path, so that they name handles made; the hearing of wire messages of a hearing of code, its hearing over chunks with what it gives read back and a rejection where it reads back as nothing; the interaction at names and the hearing of wire messages at tagged claims, the drawing of the line's slots at a bound given, and the root of the line of the verifier in hand, which is the line's verifier inside it; the law of the tree's code: the hearing of wire messages reads the compiled hearing by position and one to one, and the run of the verifier in hand does not reject at most as often as the compiled interaction is accepted over the hearing of wire messages and the line (the comparison that the entry at two services takes); the entry of the verifier at two services into the non-interactive game over the hearing of wire messages, over a law alone, and the route from the game of soundness of the verifier to the committed game of the tree provider, the entry followed by the route of the law's reading. The law at the verifier that the reader gives, checked and unable to stop, where the line's service is the line's hash, the line writes at the root of the verifier, the kinds that the stage's interaction at names hears are fixed by place, it hears at most as many commitments as the receipt keeps handles, the formats accept nothing but what they write and the format of an item reads back what it writes, is a hole |
| `QuodLibrary.Tree.Goal` | the goal of soundness of a scheme deployed at the tree provider over the line: that a scheme's generated verifier at a registry whose reader of its deployment is the tree's is the verifier in hand, and so its generated prover the prover in hand, and that the deployments of a table's assembly give them, on no hole; the context of the tree provider's game at tagged claims; the transfer of the tree provider at chunks, the route of the law's reading onto the committed game and then the route of a provider all of whose labels extract to the ideal game and the provider's game at one opening, on no hole; the error of the deployed route at a budget, the evidence's error at the counts of the extracting player and the tree provider's loss at the counts of its game; and the statement of a goal of soundness of a scheme whose generated verifier the tree's reader gives, from the law of the tree's code, the author's evidence at the ideal game of the tree provider at tagged claims, a bound of the openings and the depth of each label, and a value of the goal's error at least that error |
| `QuodLibrary.Tree.Speaks` | the law of the prover's code at the tree provider: the leaves of a vector as the commitment hashes them; the speaking group's program at names, against a chooser of coins, saying the chunk of each value and the leaves of each vector said through the kind's `send` as an oracle message, named by the count; the tie of that program to a prover at leaf payloads, which pins the path said and the transcript given; the line's chooser on paths of the compiled interaction, a commitment's chunk the format of its digest; and the law (`TreeProverLaw`): every outcome of the honest run of the prover and the verifier in hand from a pair of caches leaves later caches at whose every completion the new cells of the line start blocks of the compiled prover's path against that chooser, and accepts wherever the line's slots draw every coin of that path and the compiled interaction accepts it. Owed: the law at the prover and the verifier that the reader gives (`treeProverLaw`, a hole) |
| `QuodLibrary.Tree.Complete` | the goal of completeness at the tree provider over the line, with no error: what an outcome of the honest run at a related claim leaves, from the law of the prover's code, a record of perfect completeness at the ideal interaction of the stage at tagged claims with any output, the tie, the payloads of each end apart at every function of the tree's hash and the queries within the openings, through the compiled prover's pass; the coins of the compiled interaction as those of the hearing at leaf payloads, so every coin drawn at every seed where the slots decode each type that the hearing draws, at most the line's capacity in a block; no player wins where every coin is drawn at every seed; and the goal of a scheme at its generated verifier and prover |
| `QuodLibrary.Tree.Serving` | the reader's serving read in the theory: every label that a vocabulary admits of a kind of fixed vectors is a label of the serving of the kind's vectors (`Demonstrandum.servesItems`), with the depth of its tree the depth that the code is written at, the least depth whose tree holds the length; so every label of a kind that the tree's reader serves, and every label of a kind that a deployment chooses the tree for at a registry whose reader of it is the tree's and serves its kinds, is served there; proved |

Position supplies a position below a bound computed from values of a run.

| Module | Content |
|---|---|
| `QuodLibrary.Position.Datum` | the declarations of the unit: one total function, the sum of two positions below a bound that a size parameter names, below the same bound. It is the unit's own and not the core's, since the core's functions give a bounded value only by decoding a coin, which reads its leading bytes, and the arithmetic unit adds in a primitive field type, not below a bound that a size names; a position indexes a sequence of any kind, so it belongs to no unit of a kind |
| `QuodLibrary.Position.Spec` | the meaning of the sum: the remainder of the sum of the two positions by the bound |
| `QuodLibrary.Position.Law` | the law of the sum at an interpretation (two positions below a bound give the remainder of their sum), proved at every valid library that supplies the unit |

## Prerequisites

- [elan](https://github.com/leanprover/elan), which installs the Lean toolchain that
  `lean-toolchain` names.
- [just](https://github.com/casey/just), which runs the commands below.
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
| `proofs/` | proof assembly (`QuodProofs`), its tests (`QuodProofsTests`) and the reader and catalog examples |
| `docs/` | the [index](README.md), this guide, descriptions, checked code, selected goals and the list of holes |
| `scripts/` | the source checks, proof assembly commands and tests of the proof gate |
| `.github/` | the contribution guide, the pull request template and CI |

A directory is added with its first content, and this table with it.

A library takes every module under its root in its source folder, so the path of a module is
the path of its file under that folder: `quod/Quod/Bytes/Frame.lean` is `Quod.Bytes.Frame`.
Every file is a module of Lean's module system. Lake writes its outputs to `.lake/` at the
root of the repository, which git ignores.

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

| Module | Content |
|---|---|
| `Quod.Bytes.Natural` | the bytes of a natural: the one writer and the one reader of a natural, on lists of bytes; the formats of values import it and nothing else of the bytes |
| `Quod.Bytes.Natural.Laws` | the laws of the bytes of a natural: what is written is read back, and what is read was written, so a natural has one sequence of bytes |
| `Quod.Bytes.Frame` | the canonical bytes used for reading, writing and hashing, as lists of bytes: the reader of a value off the front of bytes with its pieces (a natural, a sequence of bytes, a fixed number of bytes with a proof of their number, text, a list, a Boolean) and their writers, the law that a reader reads back what a writer writes, which makes the writer injective, and the encoding of an item that is stored or digested, the one place where the version is written |
| `Quod.Bytes.Digest` | a digest with a proof of its 32-byte width, whether read by the frame's reader of a fixed width or computed by SHA-256 over the domain name, written as text, and the bytes |
| `Quod.Datum.Key` | the key of a declaration of the vocabulary |
| `Quod.Datum.Size` | sizes: the naturals that are known when the static parameters are, as data in one normal form (a sum of terms, each a coefficient, atoms and a power of two); their operations, replacement, which builds by the operations, values, whether a size is positive by its form, the check of scope, and the one reading of a size, its value where it is in scope |
| `Quod.Datum.Ty` | written types over sizes: a sequence's item under the two naturals that it binds (its position and the items after it), a type at a round and at the next, lifting and replacement of sizes, instantiation, equality, and the check of scope |
| `Quod.Datum.Ty.Facts` | the data and coin classes, normal sizes and the conditions for a value, including the types of supplied arguments |
| `Quod.Datum.NatExpr` | the naturals of values: an expression over the static parameters and the public naturals with subtraction, division, powers and the number of bits of a natural (`bitLength`, zero at zero), its value, its value where it is defined, and the check of scope |
| `Quod.Codec.Key` | the canonical bytes of a key; every key is read back from them |
| `Quod.Codec.Ty` | the canonical bytes of a size and of a written type; each is read back from them |
| `Quod.Codec.NatExpr` | the canonical bytes of a natural of values, a tag for each constructor in the order of the datum (the number of bits last, so that no earlier bytes change) and its parts; each is read back from them |
| `Quod.Codec.Vocabulary` | the canonical bytes of the declarations of a vocabulary and of the vocabulary; each is read back from them |
| `Quod.Codec.Def` | the canonical bytes of a definition (its header, signature and body, with every statement and expression) and of a package; each is read back from them, so two definitions with the same bytes are one |
| `Quod.Codec.Resolved` | the canonical bytes of code in hand and of a package in hand, the tree of fillers with their leading naturals; each is read back from them, so the bytes tell any two pieces of code apart |
| `Quod.Datum.Ground` | the ground types of written types at values of the static parameters, a fact at every position, and the equality of ground types as a comparison |
| `Quod.Datum.Ground.Facts` | the facts of a ground type: whether its values can be drawn uniformly, whether it is data, whether it has a value; each is the fact at one instance of what a check decides on a written type |
| `Quod.Datum.Vocabulary` | the declarations of a unit: primitive types, functions, operations and kinds of oracle message, each kind with a reader key and explicit static arguments; the class of a type parameter (any type, data, a coin type), whether a written type is of a class, and whether a kind is one of data; whether a written type is well formed in a vocabulary (in scope, its sizes in normal form, its primitive types and kinds declared, each kind at arguments of its classes); whether one vocabulary holds the declarations of another, which is how what a unit gives is stated at the vocabulary of code of several units |
| `Quod.Datum.Core` | the declarations that every unit has: the operations of an interaction and the core functions |
| `Quod.Datum.Def` | definitions and packages: expressions, statements, bodies, interfaces with parameters, signatures, slots; the two expressions that only the body of a package's operation of a kind may write, the name of a handle and the handle of the kind that a natural names |
| `Quod.Description.Description` | descriptions of an interaction: roles and steps |
| `Quod.Description.Layout` | the layout that typing returns: each step with who holds what it binds, its ground types where they are static, and the claim, output and transcript of each call; the reasons that a view or a hearer is refused |
| `Quod.Description.Local` | one local description for each viewer: a group's view of the layout (`Layout.view`), with its wires and its transcript type |
| `Quod.Description.Code` | the code of a view as folds: the live code of a group and the decision's code on a transcript, with the static call sites of each |
| `Quod.Description.Hears` | the hearer: the erasure of the verifier group's view (`View.erase`), which refuses what a hearer cannot do and says whether the hearer reads its claim, and the hearer's code |
| `Quod.Description.Demand` | the demand of coins as a fold of the hearer: for each type the most coins in one maximal run, the widest run and the most runs on a path, at the naturals of a linked description, with sizes read by the one reading of a size |
| `Quod.Description.Project` | the requested definition (live code of a group, the decision, or the hearer with or without its claim) and the corresponding sequence of child requests |
| `Quod.Description.RoleMap` | whether the players of a call site keep the child's verifier roles with the parent's, and the child request of the parent's verifier exactly where they do |
| `Quod.Description.Linked` | contracts after substitution, a bound protocol environment and its reference emission; a description in hand is checked where what fills its slots and packages is checked code that makes no handle |
| `Quod.Description.Packing` | select complementary groups and adapt positional witnesses to a single tuple |
| `Quod.Store.Graph` | items and names, exact depth-first coverage and error witnesses, replay from the completed items, and dependency order on a closed acyclic component |
| `Quod.Store.Binding` | the relation between a stored instance and code in hand, and why it rules out reachable cycles |
| `Quod.Store.Table` | check open items and bind definitions, packages and protocols in dependency order; a package that makes handles is bound like any other, and a description is not bound where what fills its slots or packages makes a handle |
| `Quod.Store.Link` | resolution of a definition or a protocol root and agreement with finite bindings |
| `Quod.Store.Programs` | selection of checked role programs and decisions with a cache local to one batch |
| `Quod.Datum.Resolved` | a linked definition with what fills its slots in hand, the type of an instance, and the check of an instance and of a whole tree of fillers in the vocabulary of whoever uses it |
| `Quod.Datum.Scheme` | goals as data: the property by key, the constructed algorithms that a goal needs (the key of a generic part, a code part and strict counts of runs and calls), the reductions and the error; and the entries of a release that the store tags |
| `Quod.Datum.Equality` | decidable equality of written code and of code in hand, so that the kernel decides an equation of generated code |
| `Quod.Datum.Selection` | versioned owners, ports, service names and a request of names |
| `Quod.Store.Tag` | the tag of a checked verifier, its characterization by bindings and first visits, the encoding of the names reached and the naturals that it hashes, which is read back, and the alternatives when two tags agree |
| `Quod.Store.Manifest` | a goal of a release with what closes it, and the manifest of a release |
| `Quod.Datum.Check.Static` | errors, scopes and static argument rules shared by calls and readers; a place knows the kind that its body provides, which is the kind of the operation of a package whose body it is, and none elsewhere |
| `Quod.Datum.Check.Vocabulary` | declaration checks, including the instantiated parameter and result types of each total reader |
| `Quod.Datum.Check.Code` | the check of a definition and of a package, which is the typing of their code (a provider's two expressions only where the body provides the kind of the handle concerned, refused elsewhere with an error of their own), whether a package makes a handle, whether code in hand is checked in a vocabulary with every filler under it, which is the one premise of the law of checked code, and whether no body in the reach of code in hand makes a handle, which the law of a handle's origin asks beside the check |
| `Quod.Datum.Check.Total` | the check of totality: code with no exit `stop`, no guarded function and no natural that may have no strict value, in itself and in every filler under it |
| `Quod.Description.Typing` | the joint environment, type and holders of each value, permissions of steps and their roles, and checking child calls; it returns the layout |
| `Quod.Description.Check` | joint typing followed by checks of generated code, and the separate public-coin condition |
| `Quod.Description.Role` | a role's program that holds only the slots and packages that its code reaches, renamed to their positions among those kept, which makes no handle where the program makes none |

The folders of `Quod`, each importing only the ones above it:

| Folder | Content |
|---|---|
| `Bytes` | the bytes of a natural, the frame of canonical bytes and the digest; they know nothing of a datum |
| `Datum` | the data that a statement is read against (keys, written types, vocabularies, definitions, code in hand, schemes), functions on it and the lemmas about those functions that the formal library reads, and under `Check` the checks of a vocabulary and of code; it imports no bytes |
| `Description` | the description of an interaction, what it gives for each role, and its check |
| `Codec` | the canonical bytes of the data, each with its reader, built from the pieces of the frame; a unit of the library imports them to compute the root of a deployment |
| `Store` | what is held by digest: linked items, the tag of a scheme, the manifest of a release |

### The library `Demonstrandum`

| Module | Content |
|---|---|
| `Demonstrandum.Substrate` | re-exports what the meaning of code needs of the probability library: computations with oracles, and handlers with a state |
| `Demonstrandum.Probability` | re-exports distributions and the relational logic |
| `Demonstrandum.Game` | a game in the probability library's shape, its two makers (a game that a player wins or loses; a game of two worlds), a budget as a hypothesis on a player; it knows a key and nothing else of code |
| `Demonstrandum.Game.Laws` | what holds of a game and its players whatever the game is: a budget is read at the names of the game's classes and at no other |
| `Demonstrandum.Semantics.Spec.Value` | the values of code, in a universal form and typed, with the writing and the reading between the two, the function that builds a sequence from a computation at each position, and the two shapes of a loop over it: to its bound with an item of each round, and up to its bound until a round gives a result; it imports the datum only |
| `Demonstrandum.Semantics.Spec.Format` | the formats of the primitive types that an interpretation gives, and the two propositions that they read back what they write and that they accept nothing else; the format of every ground type made from them (its write, and its read from the front of bytes), and a coin of a coin type from the front of bytes; it imports the datum only |
| `Demonstrandum.Semantics.Spec.Function` | the arities visible to a primitive, the obligation to return a value and the semantics of a call on universal values |
| `Demonstrandum.Semantics.Spec.Interpretation` | a checked vocabulary, its carriers, formats and function meanings, the collection of meanings from library units and the fixed core functions |
| `Demonstrandum.Semantics.Spec.Signature` | admission of an operation at static values, a process with rejection, stop and fault, and the signature of an interface |
| `Demonstrandum.Semantics.Spec.Eval` | the interpreter: the meaning of each construct as a function of the meanings of the code that it holds, the meaning of a definition and of a package by recursion on the code, and the meaning of code in hand; a size is read by the one reading of a size, a fault where it has no value; a provider's two expressions convert between a handle and its name, a fault at a value of another form |
| `Demonstrandum.Semantics.Checked.Safe` | the terms of the law of checked code: a process that never ends with a fault and stays within allowed operations, a value that reads at a type, and what an environment owes the signatures that a definition is checked against |
| `Demonstrandum.Semantics.Spec.Cost` | the cost of code in hand: for each operation and each function, the most of it on any path, read off the code at naturals, with an operation under a package counted by what answers it |
| `Demonstrandum.Semantics.Spec.Kind` | type lookup by label, admission carried by a query position, a typed request shared by decisions and the message store, and the read by the named function |
| `Demonstrandum.Semantics.Spec.Exits` | the run of a computation with the three ends of a run (a rejection, a stop, and a fault, which is the interpreter's refusal of code that no check accepts), and how its outcome is read: a return accepts, whatever the value |
| `Demonstrandum.Semantics.Spec.Run` | the run of an interaction: one side that asks and the sides that answer it, each a set of roles with its program; the run of two sides is the run with one side that answers, which the game of completeness over a channel reads |
| `Demonstrandum.Semantics.Schedule` | comparisons of processes under explicit laws for exchanging requests and observing exits |
| `Demonstrandum.Semantics.JointRun` | the conditional comparison of a linked pair of groups with the program of their union |
| `Demonstrandum.Semantics.Packing` | preservation of a live process by the witness adapter |
| `Demonstrandum.Semantics.Exits` | the equations of a run with exits |
| `Demonstrandum.Semantics.Steps` | one step of each recursion of the interpreter at each form of the code, by `rfl`: what a proof about the meaning of code rewrites by, where it would otherwise unfold the recursion |
| `Demonstrandum.Semantics.Branch` | the law of a branch on a Boolean that is not known: the arm of the Boolean |
| `Demonstrandum.Semantics.Value` | the laws of values: whether a universal value holds a handle, that a sequence of returned values is those values, that the interpreter's loop is its body at each round in order with the state passed on, and that a typed value written in the universal form reads back as itself |
| `Demonstrandum.Semantics.Function` | restriction to declared arities, agreement of applications, and the derivation of reader alignment from the vocabulary check |
| `Demonstrandum.Semantics.Signature` | existence of an interpretation over inhabited carriers and formats, absence of handles in data, data in a kind of a checked vocabulary and the law of a process at an end |
| `Demonstrandum.Semantics.Kind` | every message operation determines an admitted label, and a call with written families, the call at the ground types and a read at the label agree |
| `Demonstrandum.Semantics.Cost` | one step of the cost of code at each form of the code, by `rfl`; a proof about the cost rewrites by these and does not unfold its recursion |
| `Demonstrandum.Semantics.Format` | the laws of the formats: where the formats of the primitive types at a profile read back what they write, a value of every type of data is read back from its bytes followed by any bytes, by the typed meanings of the core functions too, and two values with the same bytes are the same value; and where those formats accept nothing but what they write, bytes from which a value of any ground type is read are the bytes of that value followed by the bytes left, so a value has one sequence of bytes; the core write applied through an interpretation is the bytes of the value in the format of its type |
| `Demonstrandum.Semantics.Types.Size` | the laws of sizes: each operation has the value of what it builds; a lifted size and a replaced size read at the values of what moved and of what replaces; a size that is positive by its form is at least one |
| `Demonstrandum.Semantics.Types.Instantiate` | the laws of written types against their evaluation: lifting, replacing naturals and substituting families, each under the type's own binders; that a well-scoped type depends on its naturals, families and public naturals within its scope only; instantiation of a type, and of its naturals alone, a type of an item at an instance, and a type at leading naturals; and the strict evaluation of a static expression against the total one; it imports the datum only |
| `Demonstrandum.Semantics.Checked.Reads` | values that read at types: by position, as code names them; and the form of a value that reads at each form of type |
| `Demonstrandum.Semantics.Checked.SafeLaws` | a safe process through what the interpreter builds a process with: a value, an end, an operation, a sequence of two, the rounds of a loop and of a search, and a run under the handler of a package; a handler that answers within an allowance answers within a wider one |
| `Demonstrandum.Semantics.Checked.Iteration` | induction for postconditions on loops and searches, shared by safety and handle provenance |
| `Demonstrandum.Semantics.Spends` | what a process performs within a budget, with its laws through a bind, the rounds of a loop and of a search, and a run under a package's handler; and the law that the meaning of code in hand performs at most what the cost of the code counts, at every measure of what performing an operation costs where code stands |
| `Demonstrandum.Semantics.Types.Facts` | the classes of written types and the existence of values given the inputs hold at every instance, and coin types are data and stay coins in a larger vocabulary |
| `Demonstrandum.Semantics.Checked.Strict` | a natural that code gives, written in scope: where it has no strict value the run stops, and its value is that of the total evaluation |
| `Demonstrandum.Semantics.Checked.Function` | why typed arguments and inhabited families at their declared arities suffice for an unguarded call to return a value |
| `Demonstrandum.Semantics.Checked.Expression` | a checked expression cannot fault and any value it gives reads at the declared type |
| `Demonstrandum.Semantics.Checked.Operation` | a checked operation statement and a checked call: safe within what the check allowed, with a value that reads at the statement's type; a checked use of an operation is admitted at every run (`admits_of_check`), so the node of an operation in scope at checked static arguments is built |
| `Demonstrandum.Semantics.Checked.Body` | a checked statement, body, sequence of statements and arms of a branch, by one induction over the code: safe within what the check allowed, with a value that reads at the type that the check found; a loop, a search, a branch and a body under a package; and a checked definition, in an environment that fits its place, at values that read at its parameters |
| `Demonstrandum.Semantics.Checked.Package` | a checked package, in an environment that fits its place: installed or no fault, and a handler that answers each operation that the package provides safely, within what it uses, from a state that reads at its state, and passes every other operation on |
| `Demonstrandum.Semantics.Checked.Congruence` | equality of processes and installed handlers for checked bodies under families agreeing at their declared arities, and replacement of fillers with equal meanings at the same leading sizes |
| `Demonstrandum.Semantics.Checked.Law` | the law of checked code: the meaning of checked code in hand and of a checked package in hand, under an interpretation of the vocabulary in which the code is checked, never ends with a fault, stays within the interface of its signature and gives a value that reads at its result; by induction on the tree |
| `Demonstrandum.Semantics.Checked.Stops` | a process that never stops, at every reply; owed, that the meaning of checked code that the check of totality admits never stops at values that read at its parameters (`total.stopFree`) |
| `Demonstrandum.Semantics.Checked.Description` | effects of checked instances of the projected verifier and decision under the actual bindings |
| `Demonstrandum.Semantics.Checked.Effects` | bounds on operations, including branches that fault, and a process that performs no operation as how it ends: a value or an exit |
| `Demonstrandum.Semantics.Checked.EffectBound` | outward operations at the bound interfaces of checked code and packages |
| `Demonstrandum.Semantics.Checked.HandleValues` | occurrences of handles in values, including nested collections |
| `Demonstrandum.Semantics.Checked.HandleFunctions` | preservation of handle provenance through core and declared functions |
| `Demonstrandum.Semantics.Checked.HandleProcesses` | handle provenance under expressions, loops, operations, calls and handlers; what a package owes the code under it for a predicate of permitted names, under an invariant of its state, which a package that makes handles proves of itself, and the run of code under a package that owes, from a state where the invariant holds |
| `Demonstrandum.Semantics.Checked.HandleOrigin` | handle provenance of all outward requests and returns of checked code that makes no handle; a body checked where no kind is provided makes no handle, and so do a checked package that provides no operation of a kind, checked code in hand whose reach provides no kind, and every program of a checked description |
| `Demonstrandum.Statement.World` | total services, restriction to an interface, routing and adversaries |
| `Demonstrandum.Statement.Sampling` | the public wire and sampling of verifier coins and private draws |
| `Demonstrandum.Statement.Messages` | the ordered table of typed messages, sends and lookup by position and full label |
| `Demonstrandum.Statement.Execution` | how a player and code share state, how code accesses the table and how a fault retains the effects of the prefix |
| `Demonstrandum.Statement.Model` | a model of a vocabulary with its services and state |
| `Demonstrandum.Statement.Ownership` | ownership of declarations, function meanings and checks on routing; the record of a unit holds the readers of deployments that it supplies, and a library's readers are its units', unit by unit |
| `Demonstrandum.Statement.Ideal.RandomOracle` | a typed projection per port and one lazy random oracle per service |
| `Demonstrandum.Statement.Assembly` | installation of the approved entries, the assembly's registry of deployments, read off its library (the statement layer's readers, then those that its units supply), so that a request of names fixes it, and the resolution of a request of names to the model of an approved assembly |
| `Demonstrandum.Statement.Deployment` | a deployment as data (the source of the coins of a block: none, the line at a purpose and a profile, or a channel; and a provider for each kind of oracle message, with no type of an item, which each label of the kind has of its own); the code of the wrappers that readers give (the verifier that runs the decision on the transcript, before a setup and after one, where the claim's stage reads the pair of the setup's public output and the statement; the verifier over a channel, which runs the hearer and then the decision and takes no proof; and the prover of the speaking group); a reader of deployments, which reads the data into a verifier, a prover and the coin types decoded, and says by a Boolean of a deployment and a kind which kinds it serves; a registry of deployments as readers, of which the first that reads a deployment reads it, which gives no verifier where its reader does not serve a kind that the deployment gives a provider, as the decision's vocabulary declares it; and the statement layer's two readers, of the transcript and of the channel, which come first in the registry of every assembly |
| `Demonstrandum.Statement.Scheme` | a checked scheme: its stages (a setup first where it has one, the claim's protocol last), one relation, a deployment as data, and the goals; the generated hearer, decision, prover's program, verifier, prover and keys at a registry of deployments; what the claim's hearer needs of its coins, read off its demand (the widest block and the coin types); and the Boolean check of admission at a registry, which asks for providers of exactly the kinds of oracle message that the stages declare, each once, and compares that need with the capacity of the deployment's source of coins and the registry's reader; and whether the registry's reader serves each kind that the deployment gives a provider, which a generated verifier implies, so admission implies it (`kindsServed_of_admitted`) and is the one check |
| `Demonstrandum.Statement.Generic` | the face of a player with the classes of its game, a generic part that reaches the adversary only by runs from a state it kept and the code part only by calls, with strict counts in its type: the runs bound the part's own run, and the calls bound the whole run that it composes (the part's own calls and those of its handler at every query of the adversary, for every adversary within the budget); the registry of generic parts by key (the identity and the straight-line extractor), each entry marked where it applies at every face of an extractor |
| `Demonstrandum.Statement.Games` | the typed run of code (its value read at a ground type; a value that does not read ends the run as a fault does), which every game uses where it hands a value of code on, and the games of the properties over the generated programs of a checked scheme: soundness, won by an acceptance of a false claim, completeness offline, the prover's proof read at the proof type, each also after a setup run honestly before the statement is chosen, its public output and the roles' results read at their types, the relation then tested at the typed pair of the output and the statement; completeness over a channel, where the generated verifier takes no proof and runs against the generated prover; straight-line knowledge at an extractor that a constructed algorithm builds, over values of their types, with the port of an extractor (the tag, the claim and the proof, and a witness) stated once beside its face and the check of code at a port; existential unforgeability under chosen messages, a search game with a signing oracle of the game's own that runs the generated prover at the signer's secret read at the witness type and notes each message that it is asked; the game in which the verifier does not reject a false claim, and a verifier that is total at a model |
| `Demonstrandum.Statement.Template` | the calling convention of the games read off the generated programs (the convention offline, after a setup, over a channel, and the key generation with one signer), and one template a property: a computable preparation of the pieces that its game takes from the registry of deployments, the scheme and the goal's construction, or none; the code that the game runs at the pieces; the game, a total function of the pieces, the model and the budget; the classes of the game's own; the law that the names of the game's classes are the model's and then the game's own; and the law that the game's output has a value. The templates of completeness, soundness, knowledge (at a construction whose part the registry marks and whose code takes the port of an extractor, at a scheme with no setup) and unforgeability, by key |
| `Demonstrandum.Statement.GoalStatement` | the statement of a goal of a checked scheme at a registry of deployments: the game that the template plays at the goal's construction, the goal's constructed algorithms within their counts, and the solvers that the registry's parts build for its reductions, within their counts, at every budget |
| `Demonstrandum.Statement.Registry` | a request whose names of units carry their arguments, checked before it is interpreted (the arity, the range and the canonical form of each argument, and no unit named twice), a registry from an accepted request to a set of whole models, with its registry of deployments, the coverage of a goal by a model at a registry of deployments (the template's preparation, the code that the game runs at the pieces run by the model, no two classes of the game of one name, the counts of the goal's algorithm and of each reduction with a value and reading the budget at the game's classes, the reductions' parts and problems with what each states of its solver at classes of the problem's game, each once, and an error that may count the game's classes; it does not fix that a reduction's part builds a solver), the statement of a goal at every model of the set, admission (the scheme's Boolean check, a known request and every model covering the goal), the statement with admission with its four failures apart, and the statement of an approved assembly as that statement at the registry of its one model, whose registry of deployments is the assembly's |
| `Demonstrandum.Theory.Interaction` | a public-coin interaction as a hearing process over any heard values and coin types, a path, the drawing of a block's coins from one seed with its ratio, and the round-by-round notion with the backward maps of knowledge; a hearing process run with a speaker and a chooser of coins, with its path, and values heard in turn and in lists of given lengths, with bounds on the number of values heard |
| `Demonstrandum.Theory.Interaction.Drawing` | drawing a single coin with the distribution of the corresponding sample |
| `Demonstrandum.Theory.Interaction.Paths` | the lemmas of the values heard along a path: along a step that hears and one that draws, and along two paths in sequence |
| `Demonstrandum.Bridge.Reading` | the strict readings of a process as a hearing and as a decision, each a map of monads in which every end with no result is a rejection or a failure; the interaction at names and at payloads of a hearer and a decision, including the law that a query resumes with its actual answer and the interaction at typed claims; the values heard at one node; a node read from universal values rejects a handle at a label that the vocabulary does not admit, since a value heard in public is of data and a receipt of a kind hears a handle of an admitted label |
| `Demonstrandum.Theory.Route` | a construction of players with its counts, and a route from a game to a list of target games with a monotone bound; a target is discharged by a bound of it |
| `Demonstrandum.Theory.StateRestoration` | a table of seeds, the replay of heard values from it, and the one maker of the games over a table, of which state restoration is the one whose keys are the claim and the heard values |
| `Demonstrandum.Theory.Oracle` | what is heard where a message may be an oracle message, the queries of a decision, an interaction whose decision asks and the same at claims read through a map, and the interaction at any representation of handles from the one at names; the ideal interaction at payloads; heard values and handles through a map of handles; the interaction at names with its output forgotten; the values heard by a positioned hearing and what follows it |
| `Demonstrandum.Theory.Commitment` | a commitment package, the compiled interaction, the committed game, the ideal game, the game of the package, and the two built players of the commitment route |
| `Demonstrandum.Theory.Line` | the line of a transcript, the non-interactive game of a line, and the built player of its route to state restoration |
| `Demonstrandum.Theory.StateRestoration.Replay` | the replay of heard values at a table given at once: its walk to the last block, and the laws of the replay under a morphism of monads |
| `Demonstrandum.Theory.StateRestoration.TableRuns` | a game over a table as one run against the probability library's random oracle, runs against a table given at once, and the costs of a player within its budget and of the replay |
| `Demonstrandum.Theory.StateRestoration.Ahead` | cells drawn ahead: a computation over the cells of a table drawn with no note commutes with a run in a world with a table, whatever note the world takes of a cell, so a world that draws cells ahead before each cell gives what the world with the table gives, read afterwards by any computation over the cells; the projection of a run's states in distribution along an invariant |
| `Demonstrandum.Theory.StateRestoration.BadCells` | the cells at which a round-by-round predicate does not go back: a winning run asks one, and a cell is one with at most the ratio times its error |
| `Demonstrandum.Theory.StateRestoration.Bound` | the route from round by round to state restoration, proved |
| `Demonstrandum.Theory.Route.Carried` | a game carried onto another by a translation of its queries, a map of states and a map of what a player gives: the two plays are one, and a player within a budget is carried within a budget of the other game's classes; a handler under a world as one handler; the advantage of a search game as its play and its referee |
| `Demonstrandum.Bridge.Decision` | agreement under valid adaptive reads, salts and additional messages, and the exact condition for returning a value in the ideal interaction |
| `Demonstrandum.Bridge.Positions` | issuance of handles during a positioned hearing and access to their messages, over messages at names whose plain part is of any type, read by a reader that keeps names (the reader of universal values, and a reader of chunks) |
| `Demonstrandum.Bridge.VectorLayout` | the serving by binary hash trees of a kind of oracle message whose payload is a vector of items of its answer type and whose read is the core function `sequence.item`: the labels served are the kind's admitted labels of that shape, at every type of item; the depth of a label from the length of its sequence, with no cap, the position read from the query's position, a leaf read back at the label's answer type, the payload of a vector and the vector of a payload, which past the length holds the item at the last position, with both laws proved from the meaning of `sequence.item`; a form of leaves that holds an item of every ground type, of which the universal values are one; some answer of an admitted label |
| `Demonstrandum.Bridge.PublicDecision` | query-only execution of a selected public decision and access on transcripts returned by the corresponding hearer of a checked description |
| `Demonstrandum.Bridge.Safety` | coverage, preservation of result types and exclusion of faults for checked runs on handle-free inputs of code that reads the world's table rightly: it makes no handle, or its operations hold no query of a kind, whatever handles it makes |
| `Demonstrandum.Bridge.Store` | a send appends its own payload and returns its handle, and a query at a stored name of the same label returns the reader’s answer without changing the store |
| `Demonstrandum.Bridge.Verdict` | transferring non-rejection on coupled runs, including the loss when one side stops or faults where the other rejects; and on one run, the game of soundness below the game in which the verifier does not reject, equal to it at a total verifier |
| `Demonstrandum.Bridge.Worlds` | service composition, state equations, sequential execution and exits |
| `Demonstrandum.Bridge.RandomOracle` | the single query and cache transition of a typed port |
| `Demonstrandum.Bridge.Assembly` | the statement of an approved assembly read out, equality to the resolved model, the registry of an assembly at a request of names, refusal, and the routes of a valid assembly |
| `Demonstrandum.Bridge.Coverage` | what the coverage of a goal fixes: the preparation and the checks of the code read off (`Model.covers_iff`), a game at every budget with a player within it (`Model.game_of_covers`), a value at every budget of every count that the goal states, which does not fall where the budget does not fall at the game's classes, and a budget of the problem's game that is nothing at a class that is not stated (`Model.counts_of_covers`, `Model.countAt_of_covers`, `Model.countsAt_of_covers`), and where the generated verifier reads the world's table rightly, no run of it on values of its parameters ends with a fault, and where the generated prover does, a run of it ends with a value of its result type or a verdict; at code that the model runs and that reads the table rightly the typed run is the run, and so is the honest run where the prover's values read at the proof type |
| `Demonstrandum.Bridge.Generic` | the parts of the registry at their keys, the solver that the identity part builds for a reduction to a problem of the game's face, the straight-line part at every face of an extractor, and the extractor that it builds: one call of the code part on the universal forms of the tag, the claim and the proof, read at the witness type |
| `Demonstrandum.Bridge.Total` | a run under a world ends with a stop only where the process does at some reply, so no run of code that the check of totality admits ends with a stop; a verifier that the check admits and that reads the world's table rightly ends every run with a verdict at a model |
| `Demonstrandum.Bridge.Direct` | the step of a send in a model's world: the wire appends the payload to what was said |
| `Demonstrandum.Bridge.Ownership` | uniqueness of providers, instances and the charge assigned to a request |
| `Demonstrandum.Bridge.Services` | preservation of other service states and the equivalence of running a player with only sampling and ideal services |
| `Demonstrandum.Theory.Line.Route` | the route of a line, from the non-interactive game to state restoration, proved by carrying the first game onto the second |
| `Demonstrandum.Theory.Oracle.Salt` | the round-by-round record of an ideal interaction at every salt, with the lemmas that neither the hearing process nor the decision reads a salt; the decision at handles through a map of salted payloads whose payloads read alike, of which leaving the salts out is one |
| `Demonstrandum.Theory.Oracle.Served` | a hearing process that rejects a set of messages at every node, which a bind, a map of its transcript and a reading of other values keep; the interaction at names at the labels that a deployment serves: a handle at a served label heard at the label, and a query at a label that is not served refused; that restricting loses nothing where the hearing rejects every handle at a label that is not served; and its ideal interaction, which accepts where the interaction's own accepts at the handles carried to their labels by a map of salted payloads whose payloads read alike |
| `Demonstrandum.Bridge.Goal` | the statement of a goal from a route of the game of its property, and the preparations and the games of the templates at the generated programs of a scheme |
| `Demonstrandum.Bridge.Knowledge` | knowledge bounds soundness: the games of knowledge and of soundness have the same players within the same budgets, every player wins the game of knowledge at least as often, a route from the game of soundness to the game of knowledge that adds nothing, and the statement of a goal of soundness with no constructed algorithm from the statement of a goal of knowledge with the same reductions and error; the preparation and the game of knowledge at a construction whose part is marked and whose code takes the port; what the referee of knowledge reads of an extractor that gives none, a value that does not read at the witness type, or a witness |
| `Demonstrandum.Bridge.Restrict` | the law that the restriction to what code reaches keeps the meaning of checked code, of a package and of a role's program |
| `Demonstrandum.Bridge.Transport` | a program heard over chunks of bytes: the reader of a chunk at the type of a node, the coin of a slot of a seed, that the program heard by a reader reads node by node as the program heard over values, the interaction over chunks of a hearing program and a decision in hand, whether a program ends with a verdict on every path, and the injective line of a root and naturals, a tag with a claim, and chunks at the address of a cell, at which two lists of naturals have no cell in common; the miss of a slot of uniform bytes at a bounded coin, the share of the values of its bits not below the size (none at a power of two, below one half), and the chance of each value of the coin, that of one value of its bits; owed: the bias of a slot at a vocabulary with no primitive coin type |
| `Demonstrandum.Bridge.Simulates` | the law of a package: a theory's handler simulates a package's handler through a projection of states, one equation for each operation, lifted to every program |
| `Demonstrandum.Bridge.Address` | the address of a cell: the root of a public specification (the version, the public semantics, the profile, the sizes, the setup and the purpose), the input of a tag, the naturals of an instance and a claim's bytes, and the cell of a root, an input and the chunks heard, injective with no assumption |
| `Demonstrandum.Bridge.LineReader` | the reader of the line, a handler of a hearing program's operations in the program's monad (`receive` reads the next chunk, `coin` opens a block with the cell and draws from its slots), its end at the bytes left, its fusion with the stream of the program's strict hearing where the program asks only `receive` and `coin` and ends with a verdict on every path; the replay run against a world that answers each cell as another computation answers it, which is that computation's replay with every state carried; and the writer of a proof in the same form |
| `Demonstrandum.Bridge.Speaker` | the speaker of a line: a program that says values and hears coins run against a chooser of coins, and its tie to the prover of a record of completeness, that it says the path of every honest run that ends; the bytes of a universal value, which do not depend on the type at which it is said; the line's coins at a path; the read-back law, that the writer of a proof says the chunks of a path's values and hears its coins, and the reader of the line, on those frames, hears the values back where each reads back from its chunk, which a Boolean does at every format; and that a coin that a hearing permits is drawn at an index in its block below the width |
| `Demonstrandum.Bridge.Units` | a unit's function in a library: through the interpretation, at a key of no core function, it is the unit's meaning, in a valid library |
| `Demonstrandum.Bridge.OracleTable` | an installation with one random function as a datum: its assembly and model, with the registry of deployments that its library's units supply, the state of the model's world from a cache, and a player of the model's game carried onto a player over the random function within the same budget |
| `Demonstrandum.Bridge.ProviderEntry` | an installation with two random functions as a datum, the line's hash and the hash of a provider's primitive: its assembly and model, the state of the model's world from two caches, the player of the model's game carried onto a player of draws, the primitive and the line's table, and the budget it keeps, with the primitive's class apart from the line's cells; what the handler asks at an operation of each service; that the built player keeps to that budget whatever the verifier, on no hole; the acceptance of an interaction compiled by a provider, replayed on a line of wire messages through a hearing of wire messages and decided in the world of the primitive; the step of each operation of the model under the map of caches, from the step of the line's service and of a sample, and the step of the primitive's service at its place in the installation; and the entry from the game of soundness of a verifier whose run does not reject at most as often as that acceptance to the non-interactive game of the compiled interaction over the hearing of wire messages, within the budget and with no loss, whose advantage is proved from the step. At the tree provider's verifier, that comparison is a field of the law of the tree's code, in the tree's unit (`QuodLibrary.Tree.TreeCodeLaw`) |
| `Demonstrandum.Bridge.Completeness` | a search game that no player wins: at a table with one random function, where the referee says no player has won from every state of the random function, the advantage is zero; owed: where the referee is the verdict of a run at the world and wins only where the run leaves a missing seed and at most a number of new cells, the advantage is at most the queries that the budget allows and that number, times the chance of a missing seed |
| `Demonstrandum.Bridge.ProviderSearch` | a search game at a table of two services that no player wins: where the referee says no player has won from the state of every pair of caches of the line's hash and the primitive's, the advantage is zero, through the built player's handler and the step of each service |
| `Demonstrandum.Bridge.Restoration` | the bound of state restoration for a verifier in a model's world that is, at every input and cache, a protocol's replay from a table of cells |
| `Demonstrandum.Theory.Transport.Frames` | a format of frames with its writer and parser, and the line of a root, a claim and the messages heard with every part framed, which is injective in all three |
| `Demonstrandum.Theory.Compose.Seq` | two interactions in sequence, the second at a claim read off the first's claim and transcript: where a path leaves the first, the backward maps, the error of a position, at which a block of the coins of both parts is charged both errors, the record of the whole from the records of the parts, a bound on its errors and its number of blocks, proved |
| `Demonstrandum.Theory.Compose.Export` | what a protocol exports for reuse over an interaction that is computed, not stored: its backward maps, its error and its record; two exports in sequence, with a bound of the error from bounds of the parts' errors, rounds of exports, an export of a checked output and at acceptance |
| `Demonstrandum.Theory.Compose.Iterate` | rounds of an interaction, each round's claim the output of the round before: the iteration, its transcript of rounds, its hearing, its hearing at the part of the claim that it turns on, its acceptance as a fold of a partial step, the record of the rounds from the record of each round, its error, at most the largest error of a round where no round starts at a coin, and its blocks |
| `Demonstrandum.Theory.Compose.Acceptance` | an interaction at its acceptance and at a checked output, and the record of a checked output from a record with an output, with the unit backward maps; the interaction at names with its output forgotten, read ideally, accepts where the ideal interaction accepts with some output |
| `Demonstrandum.Theory.Compose.Complete` | completeness as its own record: the honest run of a prover over a hearing, the chance that it is not accepted with a related output, and the record of two interactions in sequence and of rounds from the records of the parts, at a checked output and along a map of claims; the path of the honest run against a chooser of coins, which is in the support of the honest run, passes where the record has no error, and reaches its end with the prover's messages and the chooser's coins |
| `Demonstrandum.Theory.Compose.InStep` | two hearings in step at a relation of their ends, whose transcripts may be of two types: the same tree, the ends that one path reaches related; in step at two relations, in step at both; an equivalence up to the relation, kept by what follows related ends and by a weaker relation; the same shape and related ends at one path, which give it back; the paths of the one reach processes in step in the other, the coins of a block have one law on both, a bound of blocks and what a profile of coins permits carry from the other to the one, and an honest prover fails on the one no more often than on the other, proved |
| `Demonstrandum.Theory.Compose.Inside` | one interaction inside another at a claim, their hearings in step and what the first accepts at an end accepted by the second at the paired end; two that agree; an output function that selects the accepted output, and one fixed by acceptance, which selects; a round-by-round record and an export carried to an interaction inside, with the same candidates, backward maps and errors, and a record of completeness carried to one that the source is inside, where the target's output function gives the source's at the ends where it passes or selects; an interaction that hears alike and accepts no more or no less, as cases of the relation, with the outputs that the record of completeness asks; the record at acceptance and the record that the deployed route takes as records carried to an interaction inside, proved |
| `Demonstrandum.Theory.Compose.InsideSeq` | sequences one inside the other at a claim: the first parts inside, both output functions selecting, the second parts inside at the claims that accepted ends give, and of one shape at the ends where the first part accepts nothing; sequences of parts that agree agree exactly where the second parts are of one shape at those ends; at output functions equal at the ends that one path reaches they agree, and so do rounds and one first part followed by second parts that agree; rounds of parts that agree at the claims that an invariant keeps agree, and rounds of parts whose hearings are in step at a part of the claim that the rounds keep are in step, round by round; an output function of the second part fixed by acceptance gives one of the sequence; three interactions in sequence agree either way round; the shape of a sequence, at one claim or two, proved |
| `Demonstrandum.Theory.Compose.Frame` | a child carried in a frame, its claim read off the frame and its transcript and output put in the frame after, and in a product frame; two children in step at a frame's claim, accepting alike at related ends and put alike, agree carried in the frame; a child's export in a frame, at what the caller owes on the frame, with the caller's part kept beside the child's candidates and the child's output read back off the frames before and after at its accepted ends, and a child's record of completeness in a frame, its witness carried packed with the caller's part, proved |
| `Demonstrandum.Theory.Compose.Restoration` | two interactions that agree are one hearing with each end replaced by the outputs accepted there, so a game of state restoration whose verdict reads an end only through the outputs accepted there, and the game of state restoration of an interaction at a drawing, two relations and an extractor, are one game at both; hearings in step at a function of their ends are hearings alike through no map of heard values, proved |
| `Demonstrandum.Theory.Compose.Decided` | records of an interaction whose acceptance settles the relation: an export from an implication from an output accepted at an end that a path reaches, with a witness of the output relation, to a witness of the claim, with backward maps that keep the candidate and no error, coins or not; a record of completeness with no error of an interaction that hears nothing, with a prover that says nothing; an export and a record of completeness at another output relation, read at the accepted ends (the export's error and the record's prover kept), proved |
| `Demonstrandum.Theory.Transport.Stream` | a reader that hears one frame at a time from the bytes of a proof, its steps at a heard message and at a coin, its equation with the replay of written messages, and the guard under which it is the replay of the parsed list at every input |
| `Demonstrandum.Theory.Transport.Slots` | the coins of a block from a seed of slots, each decoded from its own slot at its own type; the bias and the miss of a slot, and that a uniform seed misses at a slot within the capacity as often as a uniform chunk; what a hearing permits, the coin types of every block allowed and no block wider than a width, under which a decoder that never misses always draws a block; the miss of a block, at most its width times the largest miss of a slot, proved; owed: the bound of a block of slots against uniform coins, and the drawing of slots built on it |
| `Demonstrandum.Theory.Transport.Profile` | a coin profile: a chunk, a capacity, the coin types it supports and a decoder at each, with its ratio and miss; the masked decoder, at which an unsupported coin type is a miss; what a profile permits of a hearing; the miss of a block at a profile; the source of the coins of a block, the line through a profile or a channel |
| `Demonstrandum.Theory.Transport.Reduction` | the decoder of a coin by reduction of a chunk below a bound, and its chance; the exact profile, whose bound is a multiple of every size, with ratio one, and the wide one, with `extra` bits to spare, with ratio one plus two to the minus `extra`; neither misses |
| `Demonstrandum.Theory.Interaction.Coinless` | a path with no coin, and a record of a hearing with no coin, which holds back to the start and so makes the interaction perfectly sound: a protocol with no coin and an invalid claim that it can accept has no record |
| `Demonstrandum.Theory.Line.Verifier` | the verifier of a line as a scored replay, its acceptance with no relation in it, the trivial backward map, the equation of the guarded reader's score with it, and an interaction and its round-by-round record read through a map of claims |
| `Demonstrandum.Theory.Interaction.Reads` | a hearing process of other values that is a hearing process of values read node by node, with a reader at each node that hears; the translation of a path along the reads; the bound on blocks, the error of a block with its largest value and the round-by-round record of soundness, carried from the process of values to the process of other values; the hearing through one reader at every node as one instance |
| `Demonstrandum.Theory.Interaction.Positional` | reads in which the reader of each node that hears is fixed by the claim and the wire messages heard before it, not by the coins, and one to one at each place (`PositionalReading`), and the same at claims read through a map; wire messages read place by place, one to one; the replays of the two hearings, each block's coins drawn from cells that agree at what was heard before it, which give the same transcript, and none where the wire messages do not read; state restoration of a hearing of wire messages carried onto state restoration of the hearing it reads, with the same count of cells and no loss, and with the route of a line the route from the non-interactive game of the hearing of wire messages; a hearing read through a reader of each place, which reads by position where the reader is one to one, and a hearing read as itself; proved. The total map of the trivial provider's route is not an instance |
| `Demonstrandum.Theory.Route.Keys` | a play carried onto another that wins at least as often, where under the carried state the first referee says yes at most as often as the second; and a table of seeds read through a partial map of keys, a key that reads as none answered from a table of the handler's own, with the merge of the two tables and the count of the cells asked; proved |
| `Demonstrandum.Bridge.Line` | the bound of a check on hashed lines, for every public-coin interaction with a round-by-round record, a bound on its blocks and an injective line |
| `Demonstrandum.Bridge.Deployed` | the chain from the deployed route of a provider to the statement of a goal: the entry of the game of soundness of a generated verifier into the non-interactive game of the compiled interaction over a hearing of wire messages that reads it, the deployed route from it, and the statement of a goal of soundness from that route for every provider; an interaction with no oracle message as one at names with no label, whose ideal game routes to its state restoration; the entry at a table of one service; from one equation of the run of a scheme's verifier with the acceptance of the line, the bound of its game of soundness and the statement of its goal as the deployed route at the trivial provider; and the tree provider's loss as an error of a goal |
| `Demonstrandum.Bridge.Chunks` | the frames of byte chunks: a length before each chunk |
| `Demonstrandum.Bridge.Coins` | the uniform sampler of every coin type, from the samplers of the primitive coin types: a Boolean, a bounded natural with a positive bound, a primitive type, a sequence position by position and a tuple |
| `Demonstrandum.Source.Hears` | the hearing of a description as a fold of its hearer, strict, at the interpreter's own nodes, which takes how a heard message is read, over universal values and over chunks of bytes; the hearing of a linked description; the bound of the values heard by a hearer of heard values, handles and draws, and by the public verifier of a linked description with such a hearer; a set of messages that every node rejects is rejected by every hearer and every linked description, so the public verifier of a linked description, heard at names from universal values, serves only the admitted labels |
| `Demonstrandum.Source.Decides` | the decision of a description as a fold of the view of no role, calling the interpreter only at a computation of all roles, at a told check and at a call; the decision of a linked description |
| `Demonstrandum.Source.Supported` | the class of descriptions: typed jointly, what fills them checked code that makes no handle, with a hearer whose calls reach children heard as they are called; owed, that the class projects to checked code for every group, the decision and the hearer |
| `Demonstrandum.Source.Ties` | the steps of the ties between the folds and the code that projection gives (a node, statements, a branch, a loop, a call; a read of the transcript, a told check); owed, that the hearing and the decision of a description are the meanings of its hearer's and its decision's code |
| `Demonstrandum.Source.Compose` | what a library exports: a linked description in hand with its typing, and the interaction computed from its folds, with its decision read as deciding |
| `Demonstrandum.Source.Blocks` | a frame, what the hearer and the decision hold; a block, steps of the hearer and of the decision, as an interaction between frames, the frame after it, and the frame of a claim and the reading of an output at the end; the ends of the hearer's fold, the number of entries heard, and the window, shift and entry of the decision's fold; two blocks in turn agree with the sequence of the two where the first part's decision reads as many entries as its hearer hears, and so do they followed by an interaction that hears only what the hearer holds; a block of one call agrees with the linked child carried in the frame where the call hears the child at the claim read and the decision holds the same claim, and its hearing is in step with the child's wherever the hearer holds the claim; the interaction of a linked description agrees with the block of its body from the frame of its claim; proved, on the folds and not on generated code |
| `Demonstrandum.Source.Erasure` | what the laws of blocks ask, from a description's projections: the erasure of steps has as many steps as they read entries and is the erasure of each of two parts; the view of no role and the verifier's view, which has an erasure, read the same entries step by step, so a description's body split anywhere is aligned with its hearer and is the sequence of its two blocks; a frame coherent at a renaming of the decision's positions holds the claim of a call for the hearer and the decision alike, the call is then the child in the frame, and a heard value, a shared computation, a told check and a call with no result keep the frame coherent at the renaming after them; that this renaming is the erasure's, which numbers the verifier's view, and branches, draws and handles are not covered; proved |
| `Demonstrandum.Source.Loop` | the law of a loop: the block of a loop agrees, at a frame, with the iteration of its body's block, each round from its frame (the hearer's values before the loop, and in front of the decision's the round's items and the values carried), where the hearer and the decision count the same rounds and the decision holds the values carried and the sequences read, each with an item at every round; its hearing is the rounds' at every frame; the rounds of any body between frames whose output function reads the frame after it; the body of a loop of calls; the frame of each round and the frame after the rounds are coherent at the renamings that the erasure gives the body and the loop; proved |
| `Demonstrandum.Source.LoopRounds` | a loop whose body agrees with another interaction: rounds whose bodies agree at the frames of the rounds where a kept predicate holds, both output functions selecting, with hearings in step at any two starts of the same hearer's values at a relation whose transcripts give the same entries, agree; so the block of a loop agrees with the rounds of another body where the law of a loop holds, and its hearing is in step with them at any two frames of the same hearer's values; proved |
| `Demonstrandum.Source.LoopCalls` | the law of a loop of calls: the block of a loop that calls a child at the value carried and carries the child's output agrees, at a frame whose decision holds a value first, with the rounds of the child carried in each round's frame, where the hearer and the decision count the same rounds and the child's hearing does not turn on its claim; for those rounds, an export of the rounds from the child's export at every round, between the relations of the rounds at the values carried, its error the iteration of the child's, and at most a bound of the child's error where the child's hearing never starts at a coin; a record of completeness of the rounds from the child's at every round, at the number of rounds times the child's error, whose prover says only what the child's says; proved |
| `Demonstrandum.Source.Total` | with the law of checked code and the law that code that cannot stop never stops, the hearer's code ends with a verdict, a decision that performs nothing gives its value where it does not reject, and a transcript that a hearer reaches reads at its type |
| `Demonstrandum.Theory.Provider` | a provider of a kind of oracle message: a commitment in place of the message, an opening phase sized by a bound on the queries of each label, a check that gives the table of answers it verified, the reading of a payload and how a commitment holds it, and the prover's side with its law; the compiled interaction, which answers the decision from the checked table and refuses a query outside it; the trivial provider, the provider of a commitment package, the sum of two providers and the lift to a larger primitive; the ideal game, the non-interactive game over a hearing of wire messages and over the compiled hearing as its instance, the committed game, the provider's game with its verdict and its theorem, and the deployed route, over an interaction of any output, of which the games read only whether it accepts |
| `Demonstrandum.Theory.Provider.Compile` | the trivial provider compiles an interaction to itself, its hearing, decision and acceptance, and its prover passes its check; the provider of a commitment package compiles an interaction as the package does; the values heard by a compiled interaction, from those of the interaction and of the opening phase |
| `Demonstrandum.Theory.Provider.Route` | the route of a round-by-round record from the ideal game with no target, proved; the route of the line of a compiled interaction; the trivial provider's game has nothing to win, its theorem, the carrying of its committed game onto the ideal game with no loss and within the given budget, its transfer and the deployed bound of an interaction with no oracle message |
| `Demonstrandum.Theory.Provider.Package` | the transfer of the provider of a commitment package, from the package's route with no hole of its own: its committed game is the package's, its game at one opening is the package's game of extraction, its route and transfer, and its theorem, which carries its game to the package's game of extraction |
| `Demonstrandum.Theory.Provider.Wire` | the route of a hearing of wire messages that reads a provider's compiled hearing by position and one to one, from its non-interactive game over a line of wire messages to the committed game, with no loss, proved; what a reader by position needs of an interaction at names, that what it hears at a place (a plain value, a commitment of a label, or nothing more) is fixed by the values heard before it; and the count of commitments that a hearing hears, with any number of plain values |
| `Demonstrandum.Theory.Provider.Extracting.Players` | the players built for the transfer of a provider all of whose labels extract: of the ideal game, which resolves each commitment to the payload extracted at the log at which it was first seen, and of the provider's game at one opening, which declares the commitments of each cell as it is asked and keeps the seeds of the cells that it asks in a table of its own; their budgets |
| `Demonstrandum.Theory.Provider.Extracting.Accepted` | the ideal half of the coupling of one noted play of the committed game: the ideal decision at the extracted payloads accepts no more often than the built player of the ideal game wins, through the walk of the ideal interaction over the ideal table, with no hearing first |
| `Demonstrandum.Theory.Provider.Extracting.Broken` | the half of the coupling at the provider's game: the check's table of one noted play breaks the provider no more often than the built player of the provider's game wins at one opening; the noted play is the play that walks each cell's values ahead, which is the built player's play with its table read as the cells of the opening phase, and the two replays of the opening phase hold one seed at each cell, where the opening phase hears before it draws a coin |
| `Demonstrandum.Theory.Provider.Extracting` | the transfer of a provider all of whose labels extract, whose opening phase hears before it draws a coin: the bound of the route from the case split of the committed referee and the two halves of the coupling, the route and the transfer |
| `Demonstrandum.Theory.Provider.Split` | the walk of a hearing process along heard values to its end: the replay of a process followed by another that never stands at a coin is the walk of the first and the replay of the second on the values after it, and gives nothing along more values than the two can hear; and the walk of a positioned process splits the heard values and keeps their handles; the replay along the values that a walk heard, on the table it left, gives the walk's transcript; and the walks of a positioned process from two tables related through a map of heard values give one transcript in distribution |
| `Demonstrandum.Theory.Provider.Split.Held` | the walk and the replay at a table that holds cells: a walk over held seeds and along more values, the walk with the cells drawn as they are first asked at a table that holds them or that holds no cell of the claim, the replay at values that do not all read, and one replay in distribution from two tables that hold one seed at the keys of each nonempty list of values, where the process hears before it draws a coin |
| `Demonstrandum.Theory.Provider.Referee` | the referee of a provider's committed game: its advantage after one play in the world of a package's committed game, which logs the primitive and takes note of the commitments of each cell; the replay of the compiled interaction as the walk of the interaction and the replay of the opening phase after it, where the opening phase hears before it draws a coin; the verdict of the provider's game at one opening, at its own verdict, and its advantage at one opening, the replay of the opening phase after one play; and the case split of an accepted run where every label extracts: the ideal decision at the extracted payloads accepts, or the check's table breaks the provider |
| `Demonstrandum.Theory.Provider.Opens` | the law of the prover's side under the operations: the lift to a larger primitive keeps it, since the lifted provider commits and checks as the provider does under the answers restricted to its primitive; the sum of two providers that keep it keeps it, the left prover speaking until the left opening phase ends and the right one after it; a check that verifies each item passes where each item does |
| `Demonstrandum.Theory.Provider.Complete` | the completeness of a compiled interaction, proved: a perfect record of the interaction at payloads read through the provider's read, the law of the prover's side, and at each path that the record's prover says to an end distinct handles of the payloads committed and at most the bound of queries of each label, give a run of the compiled prover (`Provider.speaker`: the record's prover with each payload as its commitment, then the provider's prover in the opening phase for the queries that the decision asks) that passes against every chooser of coins where the primitive answers as one function (`Provider.compile_spoken_passes`) |
| `Demonstrandum.Theory.Provider.Tree` | the provider of a binary hash tree over a hash of a leaf and of two digests, generic in the leaf and the depth of each label: a commitment is the root of the tree of a vector of leaves, the opening phase hears as many openings of each commitment as the bound of its label, the check recomputes each root from a leaf and its siblings and answers exactly the positions it verified, and each label extracts its vector from the log of the hash; the prover's law, proved; the values heard by its opening phase and by an interaction compiled at it; the provider's theorem at one opening under the hash drawn as it is asked, with its loss in the budget and its invariant, the depth bounded at the labels that are opened; owed: the bound of its game |
| `Demonstrandum.Theory.Provider.Blocks` | the coins that a hearing draws, of types that are ok and at most a width in a block, carried between representations of the handles heard at tables of one length, and every type permitted where a hearing draws no coin, as the opening phase of the tree provider, which hears openings, does |
| `Demonstrandum.Theory.Provider.Ideal` | the route, with no loss, between the ideal games of two interactions whose hearing processes hear alike through a one-to-one map of heard values and whose ideal interactions accept together; of it, the route between two ideal games of one interaction by a map of salted payloads that is one-to-one at each label and whose payloads read alike, from a provider's ideal game to an ideal game at other payloads salted with the provider's salted payload, and from the ideal game of a provider at the labels that it serves to the interaction's own ideal game at its own read; hearing processes that hear alike through a map of heard values, and the replay of values heard through it |
| `Demonstrandum.Theory.Provider.TreeServing` | what labels supply to be served by binary hash trees: the labels served, their layout, the payload of a vector of leaves, read as the layout reads the vector, and the vector of a payload, read as the interaction reads the payload; the honest prover's vector read by the tree provider as the interaction reads the payload, and the route, with no loss, from the tree provider's ideal game at the served labels to the interaction's own ideal game |
| `Demonstrandum.Theory.Commitment.Route` | the commitment route, from the committed game to the ideal game and the game of the package, and the route of a package from its non-interactive game |
| `Demonstrandum.Theory.Commitment.Replay` | replays of a compiled interaction: from tables that hold one seed at a key and at the key with its payloads, the compiled replay is the ideal replay with the opening heard last |
| `Demonstrandum.Theory.Commitment.Notes` | what the state of the hash notes: a commitment seen keeps its log, what taking note adds and keeps, resolving within the bound is attaching the payload extracted, and the decision at a table that answers as the payloads read |
| `Demonstrandum.Theory.Commitment.Players` | the two built players of the commitment route under the worlds of their games, as the committed game's world, and their counts |
| `Demonstrandum.Theory.Commitment.Referee` | the verdicts of the three games after one play: the committed referee is at most the ideal referee and the referee of the game of the package; and the game of a package as a play in its world and a verdict, with what a play adds to the log and to the commitments noted |

The folders of `Demonstrandum`:

| Folder | Content |
|---|---|
| `Game` (a module) | a game; it knows a key and nothing else of code |
| `Semantics/Spec` | the meaning of code: the definitions that a statement is read against |
| `Semantics` beside `Spec` | what is proved about the meaning, with the law of checked code under `Checked`, and the run of several sides |
| `Statement` | the worlds, the model, the games of the properties over a scheme's code, and the statement of a goal |
| `Theory` | the theory of interactions, over games and with no code: a module directly under it holds definitions, and the folder of the same name holds what is proved about them |
| `Bridge` | what joins code to the theory, including the hearing process, decisions over stored messages, verdicts, operations through a world and the statement of a goal from a route |
| `Source` | the hearing and the acceptance of a description on its source, and the interaction that they give, read as the composition of the theory; the schemes and the tests import it |

The modules under `Semantics` do not import `Demonstrandum.Probability`, and no module under
`Theory` imports one under `Semantics`, `Statement` or `Bridge`. The table of what each folder
imports is in `scripts/check_layers.py`, which `just check-layers` runs: a module that is added
takes the layer of its folder, and an import that the table does not have is refused.

A unit's record supplies the readers of its deployments, and a reader gives the wrapper of the
unit, which computes the root of its deployment from the canonical bytes of the code that it
links. So the module that holds a unit's wrapper and reader, named `Wrapper`, has a layer of
its own: it imports the writer of canonical bytes of code (`Quod.Codec`), and of the bytes the
frame and the natural, not the digest; of the formal library it imports what a statement does.
The read layer of a unit and a scheme's statement import it, and a statement reaches the codec
only through a wrapper that it lists: a scheme's statement over the line reaches the line's
wrapper and reader, and through them the writer of canonical bytes, and nothing of the laws, the
theory or the bridges.

### The library `QuodLibrary`

Each unit has a `Datum` for declarations and versioned references, and a `Spec`
for the interpretation that a statement may use. Auxiliary proofs live outside
these modules. Arithmetic supplies a coin type and the operations of a field.
Hash supplies a random oracle port on a typed claim and commitment. Its
fragment refers to the field without taking ownership of it. Group supplies a
group over the field, written additively, with a generator, the subtraction and
the inverse of the field, and the problem of the discrete logarithm. MessageHash
supplies a random oracle port on a group element and a message. Tree supplies the hash of a
leaf and of a node as one random function at two ports, beside the line's hash in one model,
each with a class of its own. Position supplies the sum of two positions below a bound. Separate ports
can share an instance, and each request, including a hit, uses the class of
that instance.

### The library `QuodSchemes`

Start with [selected goals](selected-goals.md). In `EqualRatio`, `Datum` holds the
description and the linked check of a proof, `Spec` fixes the checked scheme, the assembly and
the goals, `Generated` writes out the programs that projection gives and the scheme's verifier
and prover, and `Installation` proves that the request denotes this model at both positions.
`Code` and `Services` connect the interpreter to the experiment. `Protocol.Bound` gives the
mathematical interaction. `Algebra` states the two field laws. `Soundness.Rule` and
`Completeness.Rule` each take one of them. `Soundness` and `Completeness` supply the
library proofs and prove the two statements separately.
The layer check requires each proof to reach the approved statement and
refuses a dependency on the other proof through any number of imports.
It checks each scheme specification, including files below `Spec`, against
the list of approved statements and the modules they are allowed to read.
Both proofs still depend on the shared scheme datum and the generated programs, which include the
prover. In `Schnorr`, `Datum` holds the key generation, the signing of a message and the goal of
unforgeability with its reduction to the discrete logarithm, and `Spec` fixes the checked scheme
and the assembly. The template of unforgeability prepares the goal's game, but the reduction
names a generic part that the registry does not have, so no model covers the goal and its
statement is false; the tests show each of the three.

In `RepeatedRound`, `Datum` holds a round, a description of its own at a top value that hears a
value below the size, one more than the top value, and draws one, and compares the two by the
bytes that the core writes of each with the transport unit's equality of bytes; and a protocol
that calls the round in a loop over its first natural, each round at the claim that the round
before outputs and at the top value, its second natural, with a told check of the last claim.
`Spec` fixes the checked scheme deployed over the line at every count of rounds and top value,
its goals, the library of the transport unit alone and the assembly, and the statement over the
assembly's registry. `Protocol` gives the round's interaction and its records of soundness and
of completeness from its folds, the record of soundness under the unit's law of the equality of
bytes. `Loop` splits the protocol's description into its blocks, the loop of rounds, the told
check of the last claim and the shared output, reads the loop by the law of a loop of calls as
the rounds of the round, each in its round's frame, and composes the protocol's export and its
record of completeness from the round's records at every round, through the exports and the
records of the rounds of calls and of the blocks in sequence, with the equations of their errors
and their prover and the shape of the protocol's hearing, at most as many blocks as rounds.
`Generated` writes out the hearer, the decision and the speaking group's program that projection
gives and the verifier and the prover that the line's reader gives over them; `Installation`
proves the installation of the assembly, the admission of the scheme at every count and every
top value whose bits fit the line's slot of one byte, and the coverage of its two goals at every
count and every top value.
`Soundness` and `Completeness` prove the two goals separately, at every table of the line, at
every count and every top value whose bits fit the slot, from those records, through the line's
theorems, and their statements at the scheme's assembly; neither imports the other. The line's reader gives the
scheme a sender, whose speaking group takes a value below the size as its witness, which is the
relation's, so the calling convention of the prover holds. The goal of completeness rests on the
tie of that program to the prover of the protocol's record of completeness, composed from its
blocks, at every count and top value, which is a hole;
the tests prove it at one round and the size four. The error of soundness is the queries and the
rounds each at one in the size, at most one half where twice their number is at most the size;
the error of completeness is the queries and the rounds each at the share of a slot that misses a
challenge, zero at every size that is a power of two.

In `OpenedEntry`, `Datum` holds a description whose claim is a Boolean, whose hearer hears one
oracle message of the tree unit's kind of fixed vectors, a vector of four naturals, and draws one
block of three coins, two positions below the length and a natural below the size, and whose
decision computes the position asked as the sum of the two positions by the position unit,
asks the vector there and accepts where the answer is the natural drawn, or the claim is true
and the answer is zero. `Spec` fixes the checked scheme deployed at the tree provider over the
line at one handle and one opening, its relation (the claim is true and every entry of the
vector is zero), its goal of soundness, whose error is one in the size at the lines asked and
four more and the tree provider's loss, and its goal of completeness with the error zero, the
library of the transport unit, the tree unit with
the reader of the tree provider's deployments, the position unit and a unit of the kind, the
assembly of two services, the line's hash and the tree's hash, and the statement over the
assembly's registry. `Protocol` gives the decision of code as one query of the vector at the sum
of the positions, under the laws of the check (the tree unit's comparison and test of zero, and
the position unit's sum). `Relation` gives the relation's meaning: a true claim with a vector
exactly where every entry is zero, and a false claim with none. `Generated` writes out the hearer,
the decision and the speaking group's program that projection gives, the verifier and the prover
that the tree's reader gives over them, the kinds of the hearer fixed by place and its bounds of
handles and blocks. `Evidence` gives the
hearing of the ideal interaction at names in closed form, the decision's acceptance there exactly
where the answer at the sum is the natural drawn or the claim is true and the answer is zero, the
record of soundness at one block with the error one in the size, whatever the positions drawn,
and the route from the ideal game of the tree provider at tagged claims with its error.
`Installation` proves the installation of the assembly at a table of the two services, the
admission and the coverage of the goals. `Soundness` proves the goal through the tree's goal and
its statement at the scheme's assembly, with the goal's error equal to the error of the deployed
route at every budget. `Knowledge` states straight-line knowledge at the ideal game of the tree
provider, whose payload is what the provider's holding extracts from the queries of the tree's
hash: the extractor reads the vector of the commitment heard first; the record of knowledge has
the error of a block, three in four and one in a thousand and twenty-four, the chance over the
block's three coins that a vector zero at all positions but one passes with a true claim, which
bounds the rest of the block from each coin; and the state-restoration game of knowledge is
bounded by the cells asked and one at that error, at the scheme's table too. Knowledge at the
committed game of the tree provider is not stated, and the template of straight-line knowledge of
the model is not instantiated: its extractor is code that performs no operation, called on the
proof, which holds the root and one opening and not the leaves. `Completeness` gives the record
of completeness at the ideal interaction with no error, in the form that the route of
completeness through a provider takes: the honest prover of the stage commits its witness, the
vector of zeros, as a payload that answers each entry, and the decision gives the empty tuple at
every two positions and natural; at the scheme's table the payload is each entry's format at its
leaf. `Prover` proves the goal of completeness, with the error zero, through the tree's goal of
completeness and its statement at the scheme's assembly: the law of the prover's code at the
generated verifier and prover; the tie of the speaking group's program that projection gives,
written out and read by the steps of the interpreter, to the record's prover at every choice of
coins; the one commitment and the one query of each end; and every coin of the compiled
interaction drawn at every seed, since a slot of one byte decodes every coin of the block. The
tests show the player that commits zeros
accepted with a false claim with exactly one in the size, the position asked computed from both
coins (at positions one and two, the entry at three), the player that commits zero, zero, zero
and five with a true claim attaining the error of knowledge of a block exactly, the vector of
zeros in the relation, the error of the evidence of soundness at the scheme's table below the
bound of knowledge there, the route of completeness through the tree provider applying to the
record at the scheme's names, a vector with an entry zero that the relation of some entry zero would admit and
whose honest prover is refused, that the goal's error cannot leave out the tree provider's
loss, the honest proof of the generated prover accepted by the generated verifier at fixed
functions, and, at a speaking group that swaps the first position for the second in its
transcript, the tie failing and that prover's proof refused.

### The library `QuodProofs`

[Proof assembly](proof-assembly.md) consumes typed Lean rules. `Demand` reads a
proposition from its public definition. `Application` uses this helper and the Lean
toolchain to derive a term and its required mathematical inputs. `EqualRatio`
defines the two targets from the scheme specification. The import check keeps
targets, resolution, mathematical answers and scheme proofs separate. No scheme
or lower library depends on proof assembly.

The versioned manifests in [the examples](../proofs/examples/equal-ratio.toml)
supply the target and rule names. The [reader](../scripts/proof_gate.py) can
freeze the closed goals before a catalog or an author solution exists.

### Open declarations

A declaration of a library may be a hole. In that case its body is still open. [The list of
holes](holes.md) names each one and gives the form and the check. It names eleven now: three
about projection on the class of descriptions, two about coins drawn from slots, the bound of
the game of the provider of a binary hash tree, the law of the tree provider's code at the verifier that
its reader gives, the law of its code at the prover and the verifier that its reader gives, one
about totality: that no path of the
meaning of code that the check of totality admits ends with a stop, the bound of a search game
whose referee wins only where a run leaves a seed at which a slot misses a coin, and the tie of
the speaking group's program of the repeated round to the prover of its record of completeness
at every count of rounds and top value.

What is owed and not yet stated is no hole; the documentation of its module names it. Among it:
a decoder of a primitive coin type at a width that the deployment's format names, with the bias
of a slot stated for it, without which the line refuses every primitive coin type.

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
| `just test-proofs` | builds `QuodProofs`, its tests and its axiom audit |
| `just prove READER.toml CATALOG.toml` | assembles the requested goals, reports any mathematical inputs still needed and checks the resulting theorems. Use `just prove --help` for options. Needs `bwrap` |
| `just check-proof-gate` | tests partial and closed proofs, composition, replay and refusal against independently frozen demands. Needs `bwrap` |
| `just check` | runs the public tree guard, checks document links, fragments and reachability, checks tracked and trackable Lean sources for logging commands and the 1,000-line limit, compares holes with [the list](holes.md), checks for unlisted compile-time code in libraries, runs the import and package checks of `just check-layers` and tests proof selection and output handling. The kernel checks the proofs separately |
| `just check-layers` | checks the import layers, private openings, transitive dependencies of the generic goal and the approved equal-ratio statement, independence of the two proofs, imports and target roots of the axiom audits, and membership of all modules in the package's default targets |
| `just check-sandbox` | builds the default targets, the five libraries and their tests, inside the toolchain's sandbox and replays every declaration through the kernel (`lake check`). This catches unchecked declarations and refuses holes anywhere in the project. It takes minutes and needs `bwrap` |

## Tests

A test is a `#guard` in a test library, or an `example`
that the kernel checks: it runs when the module is built, says nothing when it holds and
fails the build when it does not. A test module names what it runs
by `meta import`, because the code runs while the module is elaborated; a test that the kernel
checks (an `example` closed by `rfl`) needs the plain `import` beside it. Where the two sides
of an equation are computed but the elaborator's own comparison is slow, or does no arithmetic
because a variable stands in the term, a test of `DemonstrandumTests` closes it by
`kernel_rfl`, which leaves the comparison to the kernel. To run one module's
tests: `lake build QuodTests.Bytes.Frame`.
A test module lies under the name of the folder or the module of the library that it tests
(`QuodTests.Bytes.Frame`, `DemonstrandumTests.Theory.Binding`). What tests share and is no
test lies under `Support`: what a test expects of a reading, the tactic of a computed
meaning, the commands of the test of axioms, and formats for the tests. `just check-layers`
refuses a test module anywhere else.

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
final goal theorems. `QuodProofsTests.Axioms` covers proof assembly.
The source checks require the `module` header, a directory
per name component above the file, direct audit imports, and a `#rests_on_holes`
command naming each library root. The commands run when the suites build.

## CI

The workflow `Check` runs the checks of `just check`, including the import layers and proof commands,
on a self-hosted runner for a pull request into `main` or `next` and for a push to either.
The workflow builds nothing. Run the affected libraries and tests locally. A change to
shared semantics should include all five test suites and, when the sandbox is available and
the hole list is empty, `just check-sandbox`. Report the checks and any missing validation
in the pull request. The build audits recorded axioms. The sandbox check also replays
declarations through the kernel.
