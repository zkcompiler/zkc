# Quod

Quod is a language and a compiler for cryptographic proof protocols. A source program
describes the roles of a protocol, the values each role holds, the messages they exchange and
the checks that decide acceptance. A scheme applies a protocol to concrete primitives and
states the security goals it claims.

The project has three parts, each a build unit of its own:

| Part | What it is |
|---|---|
| Quod | the language and its compiler |
| erat | the runtime: the primitives that a compiled program calls |
| Demonstrandum | the Lean library that defines the meaning of compiled programs and proves the goals of a scheme |

## Status

The branch `next` rebuilds the project from an empty tree. Of the parts above it holds the
beginning of Quod: the form in which compiled code is written as bytes and identified by a
digest. There is no language and no compiler yet; the [development guide](docs/development.md)
lists what exists. The implementation that builds today is on the
[`main` branch](https://github.com/zkcompiler/zkc/tree/main).

## Read more

- [The documentation index](docs/README.md).
- [The development guide](docs/development.md): the layout and the commands.
- [The contribution guide](.github/CONTRIBUTING.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE.md).
