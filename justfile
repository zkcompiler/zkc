# Development commands. The Lean toolchain comes from lean-toolchain through elan, and the Rust
# one from erat/rust-toolchain.toml through rustup. The Lean sources are one Lake package, whose
# recipes run from the root; the native part is the Cargo workspace erat/.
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

# Check the index of the native cases, then lint the native side as it is shipped and with its tests, and test it. It builds no Lean.
test-native:
    python3 scripts/check_native_cases.py
    cd erat && cargo fmt --check
    cd erat && cargo clippy --locked -- -D warnings
    cd erat && cargo clippy --all-targets --locked -- -D warnings
    cd erat && cargo test --locked
    python3 scripts/check_native_tests.py

# Write the cases of the native side, the examples of the releases among them, and their index again, and try the check of the bytes of a proof on these examples. It builds the schemes.
cases:
    python3 scripts/check_native_cases.py --write
    python3 scripts/try_proof_bytes.py

# Try what the check of the bytes of a proof is to refuse: wrong readings of the page, and changes of the page and of the examples by hand, with no build.
test-proof-bytes:
    python3 scripts/try_proof_bytes.py

# Run a scheme of a text on a claim and a witness, natively, and say whether its goals are proved.
[no-exit-message]
[positional-arguments]
path *words:
    @python3 scripts/run_path.py path "$@"

# Write what the native tool reads of a scheme of a text to a folder, and say its theorems.
[no-exit-message]
[positional-arguments]
instance *words:
    @python3 scripts/run_path.py instance "$@"

# Compare how `just path` and `just instance` end, on the texts of the schemes and on others.
test-path:
    python3 scripts/check_path.py

# Make each known fault of a list in a copy of the file that has it, and ask that the check that is to refuse it does.
[positional-arguments]
test-faults *words:
    python3 scripts/check_faults.py "$@"

# Time runs of `erat` beside programs that are written by hand, each function at a multiple of 64 bytes.
[positional-arguments]
measure-native *words:
    cd erat && RUSTFLAGS="-C llvm-args=-align-all-functions=6" cargo bench --locked --package erat --bench times --target-dir target/measured -- "$@"

# Time verdicts in Lean on claims of sum-check and of the tree of products, at 10 to 14 variables.
measure-lean:
    cd erat && cargo build --locked --release --bin erat --target-dir target
    python3 scripts/run_main.py QuodSchemesTests.Support.TimeVerdicts erat/target/release/erat

# Count the lines that each published theorem rests on in the folders of the schemes, beside those of its text.
count-lines:
    python3 scripts/run_main.py QuodSchemesTests.Support.CountLines schemes

# Count the lines that the statement of each published theorem leads to: an upper bound on the declarations to read to know what it says.
count-lines-to-read:
    python3 scripts/run_main.py QuodSchemesTests.Support.CountLinesToRead

# Write the module of data beside each text again. It builds what reads a text, and not the modules.
data:
    python3 scripts/run_main.py QuodTests.Cli.WriteData quod/QuodTests
    python3 scripts/run_main.py QuodSchemesTests.Support.WriteData schemes/QuodSchemes schemes/QuodSchemesTests
    python3 scripts/check_texts.py

# Write the theorems of the releases again, with what is hashed for their digests and for what the units of each instance declare. The examples are of `just cases`.
releases:
    python3 scripts/run_main.py QuodSchemesTests.Support.WriteReleases releases
    python3 scripts/check_digests.py
    python3 scripts/check_proof_bytes.py

# Check the public tree, documents, layers, native cases, digests, the rules for the bytes of a proof and the data of texts without a build, and then the two that read every Lean source whole: hygiene and holes.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py
    python3 scripts/check_layers.py
    python3 scripts/check_native_cases.py
    python3 scripts/check_digests.py
    python3 scripts/check_proof_bytes.py
    python3 scripts/check_texts.py
    python3 scripts/check_lean_hygiene.py
    python3 scripts/check_holes.py

# Check which module imports which, with no build: the layers, private openings, what a goal's statement reaches.
check-layers:
    python3 scripts/check_layers.py

# Hash what the releases hold outside Lean and compare with the digests that their theorems name, with no build.
check-digests:
    python3 scripts/check_digests.py

# Print every module with the first line of its module text, by folder.
modules:
    python3 scripts/list_modules.py

# Build the libraries and their tests in the toolchain's sandbox, read their axioms and replay them through the kernel. It takes minutes.
check-sandbox:
    lake check

# Replay through the kernel what the published theorems of the schemes rest on, from the modules as they are built. It takes minutes.
check-published:
    python3 scripts/check_published.py

# Build the default targets and import all their modules into one environment, as `check-sandbox` does first.
check-together:
    python3 scripts/check_together.py
