# Development commands. The Lean toolchain comes from lean/compiler/lean-toolchain through elan.
set shell := ["bash", "--noprofile", "--norc", "-euo", "pipefail", "-c"]
set positional-arguments

# List the recipes.
default:
    @just --list --unsorted

# Build the compiler package default targets: core, vocabulary, subject library and audit. A module that logs fails the build.
build:
    cd lean/compiler && lake build --iofail

# Fast inner-loop and PR gate: static checks, library-only kernel audit, frontend suite and printed packages.
test-fast:
    just check
    just audit-libs
    just test-frontend
    just test-packages

# Build and test the compiler package (including core and vocabulary tests) and run the full compiler audit.
test:
    cd lean/compiler && lake build --iofail && lake build --iofail ZkcCoreTests ZkcVocabularyTests && lake test
    just audit

# Check source verifier certificates and replay the interactive formal library through the kernel.
test-interactive:
    cd lean/compiler && lake build --iofail Zkc.Tools.Audit
    cd lean/formal && lake build --iofail ZkcFormal.Interactive ZkcFormalTests.Interactive ZkcFormalTests.Reuse.Controls ZkcFormalTests.SourceHonestSumcheck
    cd lean/formal && lake lean checks/SourceProtocols.lean
    cd lean/formal && lake lean checks/OracleNames.lean
    cd lean/formal && lake lean checks/WorldObservation.lean
    cd lean/formal && lake env lean --run checks/AuditInteractive.lean

# Check source draw charges, the kernel's counts, the direct publications and the charge issuer.
test-written-charge: _charge-checks
    cd lean/formal && lake lean checks/ReplayCharge.lean

# Run the unified compiled driver for the written-subject and charge checks, judging all accepted pairs in one `lake comparator` run.
_charge-checks *args:
    cd lean/formal && lake build --iofail && lake build zkc-formal-checks && lake exe zkc-formal-checks {{args}}

# Build the public formal package and audit its dependencies and proof controls.
test-formal:
    cd lean/formal && lake build --iofail && lake test
    just _charge-checks

# Build the frontend libraries and run the source, generated-view and frontend driver suites.
test-frontend:
    cd lean/compiler && lake build --iofail ZkcFrontend ZkcFrontendTools ZkcFrontendTests zkc-syntax zkc-check zkc-frontend-tests
    cd lean/compiler && lake exe zkc-frontend-tests
    cd lean/compiler && python3 scripts/test_written_goals.py

# Print every admitted example root as a Lean module in which the kernel elaborates the program, compare each with its source, read a fixture back, and refuse four controls.
test-packages:
    cd lean/compiler && lake build --iofail Zkc.Frontend.Written.Package ZkcKernel Zkc.Tests.Frontend.PrintedPackageSupport Zkc.Tests.Frontend.PrintedFixtureCoverage zkc-printed-packages
    cd lean/compiler && lake exe zkc-printed-packages

# Export the written knowledge claim and kernel-check the returning fork and source mutations.
test-written-knowledge:
    cd lean/compiler && lake build --iofail zkc-knowledge Zkc.Tools.Audit
    cd lean/formal && lake build --iofail ZkcFormal.Written.GroupReplay ZkcFormal.Written.FiniteModel ZkcFormalTools.Policy
    cd lean/formal && lake env python3 checks/written_knowledge.py

# Run the full validation suite across compiler, frontend, printed packages, formal proofs, interactive certificates and written knowledge.
test-all:
    just check
    just test
    just test-frontend
    just test-packages
    just test-formal
    just test-interactive
    just test-written-knowledge

# Fast library-only compiler audit: coverage, core, vocabulary, subject library and controls (skips test-library replay).
audit-libs:
    cd lean/compiler && lake build --iofail zkc-audit && lake exe zkc-audit --libs-only

# Check compiler library coverage and audit the package: the kernel's replay of the core, the vocabulary, the subject library and the tests of the first two, no `sorry`, no axiom beyond `propext` and `Quot.sound`, the import rules.
audit:
    cd lean/compiler && lake build --iofail ZkcCoreTests ZkcVocabularyTests zkc-audit && lake exe zkc-audit

# Run the checks that need no build: the public tree, the documents and the generated Unicode tables.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py --all
    python3 lean/compiler/scripts/generate_unicode_tables.py --check
