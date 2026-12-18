# Contributing to Quod

Thank you for your interest in contributing. Quod is an early research
compiler for cryptographic proof protocols, and contributions of all kinds
are welcome — bug reports, tests, documentation, and code.

One thing to know before you start. Changes to the meaning of a language, to
the identity of a compiled program or a proof, and to security claims carry
more review than ordinary implementation changes, because a mistake there is
not a bug in a feature: it changes what a compiled program means, or what a
judgment is taken to have established.
The [change requirements](#change-requirements) below say what those changes
are expected to carry.

## Table of contents

- [Code of conduct](#code-of-conduct)
- [Where to look first](#where-to-look-first)
- [Submitting a pull request](#submitting-a-pull-request)
- [Commit and pull request messages](#commit-and-pull-request-messages)
- [Change requirements](#change-requirements)

## Code of conduct

Be respectful and assume good faith. Technical disagreement is welcome and
is settled against the specification and the evidence, not against seniority
or volume.

## Where to look first

| To find out | Read |
|---|---|
| What the project is and what this branch holds | [README](../README.md) |
| Which documents exist | [Documentation index](../docs/README.md) |
| The layout and how to run the checks | [Development guide](../docs/development.md) |

## Submitting a pull request

The branch `next` rebuilds the project from an empty tree. Work for it happens
on a branch cut from `next` and lands through a pull request whose base is
`next`; nothing is pushed to `next` or to `main` directly. Branch names are
short and topical — `feat/…`, `fix/…`, `docs/…`, `test/…`.

1. Run the checks that the change needs, as the
   [development guide](../docs/development.md) describes. Every change runs
   `just check`, including the import checks that CI runs. CI builds nothing.
   Build affected libraries and tests locally with `just test` for Quod,
   `just test-demonstrandum` for Demonstrandum, `just test-library` for the
   units, `just test-schemes` for the schemes and `just test-proofs` for proof
   assembly. For changes to the proof gate, run `just check-proof-gate` when
   the sandbox is available. For shared semantics, run all five suites and
   include a kernel replay with `just check-sandbox` when
   the hole list is empty and the sandbox is available. Report the results
   and any limits on validation in the pull request.
2. Open the pull request and write its title and body as described below.
   The [pull request template](PULL_REQUEST_TEMPLATE.md) gives the sections.
3. Respond to review on the branch. What review confirms is fixed in the
   same pull request rather than deferred to a later one.

Pull requests merge by squash and do not stand on one another. `next` is not
merged into `main`: `main` keeps the previous implementation until `next`
takes its place as the default branch.

## Commit and pull request messages

Because pull requests merge by squash, **the pull request title becomes the
commit subject on the base branch, and the pull request body becomes the
commit message.** Write both for someone reading `git log` later.

### Format

Titles follow [Conventional Commits](https://www.conventionalcommits.org/):

```
<type>: <description>
```

The type is one of `feat`, `fix`, `docs`, `test`, `refactor`, `perf`,
`chore`, or `ci`. Scopes are not used at present; the component boundaries
are still moving, and an unstable taxonomy is worse than none.

Write the description in the imperative mood, so that it completes the
sentence *"applying this commit will …"* — `add the query phase`, not
`added the query phase` or `the query phase`. Keep it under about seventy
characters, lower case after the type, and with no trailing period. Name
what the change *is*; what it contains is the body's job.

### The body

Write prose first, then two bulleted sections:

- **Verification** — what was run and what it covered. Test counts and suite
  names are more useful than "tests pass".
- **Decisions** — the choices the change rests on, and why.

Do not hard-wrap lines in the pull request body.

Commit messages on a branch need only their subject line. The reasoning
belongs in the pull request body, which is what survives the squash.

## Change requirements

- **Tests.** Test at the level the change acts, and add a negative test for
  every refusal a change introduces.
- **Semantics.** Update the document that owns a definition with the change
  to it. Keep the definition of a language and the coverage of its
  implementation distinct; do not weaken a definition to match a missing
  implementation.
- **Proofs.** A theorem is accepted by Lean's kernel and uses neither `sorry`
  nor an axiom beyond `propext`, `Quot.sound` and `Classical.choice`, the one
  list of the repository. The one exception is a hole: `next` is built
  top-down, so a declaration whose body is still open may be `sorry` in the
  exact form that [the list of holes](../docs/holes.md) gives, with a row in
  that list. `just check` refuses a `sorry` anywhere else and a list that
  differs from the sources. A change that adds a hole adds its row and says
  why the body waits; a change that fills one removes the row. A theorem that
  reaches a hole is not a result. A build leaves no message: a module logs nothing
  when it is built, and a check that runs at the build fails with an error
  and says nothing when it passes.
- **Formats and identities.** Version persisted or exchanged formats and
  cryptographic byte constructions. Publish a change of a format with the
  change to its readers and writers. Maintain one current form with an exact
  shape; do not add compatibility readers.
- **Diagnostics.** Rule identifiers are the stable surface and message prose
  is not, so a new refusal is asserted by a test that names the identifier.
- **Security rules and judgments.** Keep what a judgment rests on explicit.
  A citation is not a proof of what it cites, and a passing test is not a
  judgment.
- **External dependencies.** Pin exact versions in the file that owns them:
  the toolchain file and the manifest of a package, or the workflow for an
  action. Code adapted from elsewhere names its source in the file that holds
  it.
- **Documentation.** Update whatever the change makes wrong or incomplete, in
  the document that owns it, and keep `just check` passing.

Build outputs and private development records are not committed.
