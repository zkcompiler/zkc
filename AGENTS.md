# Working on Quod

Read `AGENTS.local.md` if present.

## Project context

- Follow [the contribution guide](.github/CONTRIBUTING.md) for repository changes. A pull request for this branch names `next` as its base.
- Use [the documentation index](docs/README.md) to find relevant documents. Read what the task needs.

## Code navigation

- For text searches, use rg.
- For symbol navigation in C++, Rust, and Python, use LSP.
- For Lean work, use Lean Beam. Follow the `lean-beam` skill for tooling.

## Development

- Write code, comments, and technical documentation in English.
- Use descriptive names in shipped code and documentation, without internal task numbers or research shorthand.

## Validation

- Use [the development guide](docs/development.md) for the layout and the commands.
- `just check` needs no build and is what CI runs.
- For Lean development, start with focused checks and incremental builds. Reuse valid results and avoid redundant checks; run expensive integration checks after changes stabilize, and repeat validation when relevant changes, failures, or unresolved concerns justify it.
