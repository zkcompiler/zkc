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

# Build the package `demonstrandum`. The first build fetches and builds its dependencies.
build-demonstrandum:
    cd demonstrandum && lake build --iofail

# Build `demonstrandum` and its tests.
test-demonstrandum:
    cd demonstrandum && lake build --iofail Demonstrandum DemonstrandumTests

# Run the checks that need no build: the public tree, the documents, Lean source hygiene and the holes.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py
    python3 scripts/check_lean_hygiene.py
    python3 scripts/check_holes.py
