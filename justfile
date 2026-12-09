# Development commands.
set shell := ["bash", "--noprofile", "--norc", "-euo", "pipefail", "-c"]

# List the recipes.
default:
    @just --list --unsorted

# Run the checks that need no build: the public tree and the documents.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py
