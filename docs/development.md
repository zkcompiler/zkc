# Development

## Prerequisites

- [elan](https://github.com/leanprover/elan), which installs the Lean toolchain that
  `quod/lean-toolchain` names.
- [just](https://github.com/casey/just), which runs the commands below.
- Python 3 and git for the checks. The scripts use the standard library.

## Layout

| Path | Content |
|---|---|
| `quod/` | the Lake package `quod`, with no dependency: the library (`Quod`) and its tests (`QuodTests`) |
| `docs/` | the documentation index and this guide |
| `scripts/` | the document checker and the Lean source check |
| `.github/` | the contribution guide, the pull request template and CI |

A directory is added with its first content, and this table with it.

A Lake package here has one source root, so the path of a module is the path of its file:
`quod/Quod/Datum/Bytes.lean` is `Quod.Datum.Bytes`. Every file is a module of Lean's module
system. Lake writes the outputs of a package to its `.lake/` directory, which git ignores.

### The package `quod`

| Module | Content |
|---|---|
| `Quod.Datum.Bytes` | the canonical bytes: the one form in which a datum is written, read and hashed |
| `Quod.Datum.Digest` | the digest of canonical bytes (SHA-256) |
| `Quod.Datum.Key` | the key of a declaration of the vocabulary |
| `Quod.Datum.Ty` | static expressions and written types, their ground types at values of the static parameters, the check of scope, and their canonical bytes |

`Quod.Datum` holds data and functions on data, and no proof.

## Commands

Run every command from the root of the repository.

| Command | What it does |
|---|---|
| `just` | lists the recipes |
| `just build` | builds `quod`; a module that logs fails the build |
| `just test` | builds `quod` and its tests |
| `just check` | checks that the tree carries no path reserved for non-public material; the local links, heading fragments and reachability of every Markdown page; and that no Lean source that git tracks or would track holds one of the listed commands that log outside `#guard_msgs`, or more than 1,000 lines |

## Tests

A test is a `#guard` in a module of `QuodTests`: it runs when the module is built, says
nothing when it holds and fails the build when it does not. A test module names what it runs
by `meta import`, because the code runs while the module is elaborated; a test that the kernel
checks (an `example` closed by `rfl`) needs the plain `import` beside it. To run one module's
tests: `cd quod && lake build QuodTests.Datum.Bytes`.

## CI

The workflow `Check` runs the steps of `just check` on a self-hosted runner, for a pull
request into `main` or `next` and for a push to either. It builds nothing.
