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
| [`Quod`](../quod/Quod) | the data of the compiler: code, descriptions, canonical bytes, the store; and the frontend, which turns a text into code and descriptions | nothing of the others |
| [`Demonstrandum`](../demonstrandum/Demonstrandum) | what is proved for every protocol: the meaning of code, the statements, the theory, and what joins code to the theory | `Quod` |
| [`QuodLibrary`](../library/QuodLibrary) | the units: components written in code, each with its meaning and its law | the two above |
| [`QuodSchemes`](../schemes/QuodSchemes) | the schemes: a protocol with its deployment, its statement and the proofs of its goals | the three above |

Each has its tests beside it. Which folder may import which is a table in
`scripts/check_layers.py`, checked by `just check`: a module takes the layer of its folder, and
an import outside the table is refused.

Beside them stands `erat`, a Cargo workspace with no Lean in it. It reads and writes the canonical
bytes of code in hand (`erat-code`), runs them (`erat-run`), and computes what the hash of a
deployment answers (`erat`). Nothing of it is proved: it is a second implementation, and
[its tests](development.md#tests-of-the-native-side) compare it with Lean's on cases that Lean
writes.

## The layers of `Demonstrandum`

| Folder | Question it answers |
|---|---|
| `Semantics` | what does code mean when it runs? |
| `Statement` | what does a goal state: which game, over which programs, in which world? |
| `Theory` | what is an interaction, and what bounds its games? No code. |
| `Source` | does the code generated from a description do what the description says? |
| `Bridge` | does a program in a world behave as an interaction of the theory does? |

A reader who wants to know what a theorem says reads `Statement`, the data in `Quod` and the
definitions of meaning under `Semantics/Spec`. Nothing under `Statement` imports the theory, a law
of the meaning or a bridge.

`Bridge` is divided by what is joined:

| Folder | Content |
|---|---|
| `Bridge/World` | one operation through a model's world: services, ownership, the store of messages, a unit's function, coverage, and that checked code cannot fault |
| `Bridge/Program` | a program read as a hearing, a speaking or a decision of the theory, and a process with every end read as a rejection |
| `Bridge/Table` | the game at one random function: its search game, state restoration, completeness |
| `Bridge/Line` | the line: chunks of bytes, the address of a cell, the reader and the speaker of a line |
| `Bridge/Provider` | the game at two random functions, the line's and a commitment's, and the serving of vectors |
| `Bridge/Goal` | the last steps: from a route of the theory to the statement of a goal |

## What is published of a scheme

A user of a verifier reads a theorem that names no scheme and no description:
[`Sound` or `Complete`](../demonstrandum/Demonstrandum/Statement/Published.lean) at the digest of an
instance, what the primitive types stand for, the type of a claim, the type of a witness, the
relation between the two and the bound. An instance is a closed deployment, the naturals of a run
and the verifier's code, and its digest is SHA-256 of canonical bytes that name the code by its own
digest. The deployment names each unit that it uses with a pin: the digest of what the unit
declares, and the digest of its meaning.
[`QuodSchemes.RepeatedRound`](../schemes/QuodSchemes/RepeatedRound/Published.lean) is published so
at one digest. [`QuodSchemes.EqualRatioLine`](../schemes/QuodSchemes/EqualRatioLine/Published.lean)
has the same two statements over every field of prime order that a slot reduces to: the deployment
gives the modulus, and the statement says that the primitive type is the integers modulo it.

## The components of a scheme

A scheme is made of three kinds of code, and each has its own theorem that the code behaves as
the theory says.

| Component | Its theory | What joins them | Its code | Proved |
|---|---|---|---|---|
| the programs generated from a description | the description itself | `Source` | generated, not written | yes, for every description |
| the line: messages as bytes, coins from a hash | `Theory/Line`, `Theory/Transport` | `Bridge/Table`, `Bridge/Line` | [`QuodLibrary/Transport`](../library/QuodLibrary/Transport) | yes |
| a provider: a vector heard as a commitment and read by openings | `Theory/Provider` | `Bridge/Provider` | [`QuodLibrary/Provider`](../library/QuodLibrary/Provider), and a commitment such as [`QuodLibrary/Tree`](../library/QuodLibrary/Tree) | the theory's bound and the law of the code at the verifier, yes; the law of the code at the prover is stated, and the [list of holes](holes.md) says whether it is open |

A scheme whose stage sends an oracle message rests on two laws of the provider's code: one at
the verifier, stated once for every commitment, which its soundness takes, and one at the
prover, which its completeness takes. A scheme with no oracle message takes neither. Which
declarations are open, and which goals rest on them, is said in one place, the
[list of holes](holes.md).

A provider is written once over a commitment's code. A commitment supplies its code, its share
(what its code is against the theory: its types and readers, the operation that asks its hash,
its check and its answers) and its soundness. The binary hash tree is the one commitment of the
library.

## What has no code yet

The printer of the programs that run, the command line, and the gate of a release have layers in
the table and no module. The frontend reads a text of [the language](language.md) at the units that
the text uses and gives its types, its definitions, the descriptions of its protocols, its
relations, and its schemes with their deployments and goals. No program of a release is made from
a text. Of the properties, the two of zero knowledge and strong unforgeability have no template. Of
the protocols, the library holds no sumcheck and no proximity test: the schemes are small ones that
exercise the parts. The
[list of holes](holes.md) names the parts that have no declaration. `erat` runs programs in its
tests alone: it has no command that proves or verifies from files.
