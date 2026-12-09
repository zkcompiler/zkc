# Development

## Prerequisites

- [just](https://github.com/casey/just), which runs the commands below.
- Python 3 and git for the document checker. The script uses the standard library.

## Layout

| Path | Content |
|---|---|
| `docs/` | the documentation index and this guide |
| `scripts/check_docs.py` | the document checker |
| `.github/` | the contribution guide, the pull request template and CI |

A directory is added with its first content, and this table with it.

## Commands

Run every command from the root of the repository.

| Command | What it does |
|---|---|
| `just` | lists the recipes |
| `just check` | checks that the tree carries no path reserved for non-public material, and checks the local links, heading fragments and reachability of every Markdown page |

## CI

The workflow `Check` runs the steps of `just check` on a self-hosted runner, for a pull
request into `main` or `next` and for a push to either. It builds nothing.
