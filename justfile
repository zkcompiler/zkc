# Development commands. The Lean toolchain comes from lean-toolchain through elan. The
# repository is one Lake package; each recipe builds libraries of it from the root.
set shell := ["bash", "--noprofile", "--norc", "-euo", "pipefail", "-c"]

# List the recipes.
default:
    @just --list --unsorted

# Build the library `Quod`. A module that logs fails the build.
build:
    lake build --iofail Quod

# Build `Quod` and its tests. A test is a check that runs at the build and fails it.
test:
    lake build --iofail Quod QuodTests

# Build the library `Demonstrandum`. The first build also builds what it imports of the requirements.
build-demonstrandum:
    lake build --iofail Demonstrandum

# Build `Demonstrandum` and its tests.
test-demonstrandum:
    lake build --iofail Demonstrandum DemonstrandumTests

# Build the library units and their interpretations.
build-library:
    lake build --iofail QuodLibrary

# Build the library units and their tests.
test-library:
    lake build --iofail QuodLibrary QuodLibraryTests

# Build the schemes, their statements and proofs.
build-schemes:
    lake build --iofail QuodSchemes

# Build the schemes and their tests.
test-schemes:
    lake build --iofail QuodSchemes QuodSchemesTests

# Check the public tree, documents, Lean sources, holes, import layers and digests without a build.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py
    python3 scripts/check_lean_hygiene.py
    python3 scripts/check_holes.py
    python3 scripts/check_layers.py
    python3 scripts/check_digests.py

# Check which module imports which, with no build: the layers, private openings, what a goal's statement reaches.
check-layers:
    python3 scripts/check_layers.py

# Hash the bytes of the schemes' programs outside Lean and compare with the digests that the tests pin, with no build.
check-digests:
    python3 scripts/check_digests.py

# Print every module with the first line of its module text, by folder.
modules:
    python3 scripts/list_modules.py

# Build the libraries and their tests in the toolchain's sandbox and replay them through the kernel. It takes minutes.
check-sandbox:
    lake check
