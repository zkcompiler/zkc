# Quod

Quod is a language and a compiler for cryptographic proof protocols. A source program
describes the roles of a protocol, the values each role holds, the messages they exchange and
the checks that decide acceptance. A scheme applies a protocol to concrete primitives and
states the security goals it claims.

The project has three parts:

| Part | What it is |
|---|---|
| Quod | the language and its compiler |
| erat | the native side: what reads and runs a compiled program, and the primitives that it calls |
| Demonstrandum | the Lean library that defines the meaning of compiled programs and proves the goals of a scheme |

## Status

The `next` branch is rebuilding Quod. Lean defines the compiled data, checks and links
joint descriptions, interprets the resulting programs and runs security games. The
[example of an opened entry](docs/selected-goals.md) proves soundness and completeness
of generated code that commits to its message, with two ideal random oracles. The
account of [checked code](docs/composing-code.md) explains the separate results on
generated roles, stored messages and decisions.

These results concern typed execution in Lean. The frontend turns the definitions, the
relations and the protocols of a [text of the language](docs/language.md) into code
and descriptions, and its schemes into deployments and goals. General deployment from a
description is still ahead on this branch. What is published of a scheme is a theorem about
the program that a digest names, and a [release](docs/development.md#releases) has the bytes
behind that digest.
Of the native side, `erat` holds the reader and writer of the canonical bytes of code,
an interpreter that runs them with the hash of a deployment, and a command that reads a
release, and proves and verifies with files. All are tested against Lean's definitions and rest
on no proof.
The [table of holes](docs/holes.md) lists the proofs that are still open; the results on
the opened entry rest on none of them. The [development guide](docs/development.md)
lists the current libraries and their tests. The earlier implementation remains on
[`main`](https://github.com/zkcompiler/zkc/tree/main).

## Read more

- [The documentation index](docs/README.md).
- [The development guide](docs/development.md): the layout and the commands.
- [The contribution guide](.github/CONTRIBUTING.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE.md).
