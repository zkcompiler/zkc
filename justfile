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

# Build proof assembly, its examples and its axiom audit.
test-proofs:
    lake build --iofail QuodProofs QuodProofsTests

# Apply the equal-ratio rules and compare the result to the reader's demand.
[positional-arguments]
prove-equal-ratio *args:
    @python3 scripts/assemble_proofs.py "$@"

# Replay and compare selected exports, including submissions that must be refused.
check-proof-gate:
    python3 scripts/test_proof_gate.py

# Check the public tree, documents, Lean sources, layers and proof commands without a build.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py
    python3 scripts/check_lean_hygiene.py
    python3 scripts/check_holes.py
    python3 scripts/check_layers.py
    python3 scripts/test_proof_gate.py ProofCommands

# Check which module imports which, with no build: the layers, private openings, what a goal's statement reaches.
check-layers:
    python3 scripts/check_layers.py

# Build the libraries and their tests in the toolchain's sandbox and replay them through the kernel. It takes minutes.
check-sandbox:
    lake check
