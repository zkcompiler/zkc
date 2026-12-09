# Development commands. The Lean toolchain comes from quod/lean-toolchain through elan.
set shell := ["bash", "--noprofile", "--norc", "-euo", "pipefail", "-c"]

# List the recipes.
default:
    @just --list --unsorted

# Build the package `quod`. A module that logs fails the build.
build:
    cd quod && lake build --iofail

# Build `quod` and its tests. A test is a check that runs at the build and fails it.
test:
    cd quod && lake build --iofail Quod QuodTests

# Run the checks that need no build: the public tree, the documents and Lean source hygiene.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py
    python3 scripts/check_lean_hygiene.py
