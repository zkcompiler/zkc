# Development commands. The Lean toolchain comes from lean/compiler/lean-toolchain through elan.
set shell := ["bash", "--noprofile", "--norc", "-euo", "pipefail", "-c"]
set positional-arguments

# Share content-addressed Lake build artifacts across worktrees and branch switches by default.
# Both Lean packages set `restoreAllArtifacts = true` so `.olean`/`.olean.private` remain materialized
# in `.lake/build/lib/lean` for audits and exports. Sandboxed subject projects explicitly disable caching.
# Override `LAKE_CACHE_DIR` to place the cache on the same filesystem as worktrees for zero-copy hardlinks,
# or pass `LAKE_ARTIFACT_CACHE=false` / `LAKE_CACHE_DIR=""` for a cold isolated build.
export LAKE_ARTIFACT_CACHE := env("LAKE_ARTIFACT_CACHE", "true")
export LAKE_RESTORE_ARTIFACTS := env("LAKE_RESTORE_ARTIFACTS", "true")

# List the recipes.
default:
    @just --list --unsorted

# Build the compiler package default targets: core, vocabulary, subject library and audit. A module that logs fails the build.
build:
    cd lean/compiler && lake build --iofail

# Build and test the compiler package (including core and vocabulary tests) and run the library replay + test metadata/axiom audit.
test:
    cd lean/compiler && lake build --iofail && lake build --iofail ZkcCoreTests ZkcVocabularyTests && lake test
    cd lean/compiler && lake build --iofail zkc-audit && lake exe zkc-audit --no-test-replay

# Check source verifier certificates, world-observation projection, and replay the interactive formal libraries through the kernel.
test-interactive *args:
    cd lean/compiler && lake build --iofail Zkc.Tools.Audit
    cd lean/formal && lake build --iofail ZkcFormal.Interactive ZkcFormal.ProcessJudgment ZkcFormal.WorldObservation ZkcFormalTests.Interactive ZkcFormalTests.WorldObservation ZkcFormalTests.Reuse.Controls ZkcFormalTests.SourceHonestSumcheck ZkcFormalTools.InteractiveChecks
    cd lean/formal && lake exe zkc-interactive-checks {{args}}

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
test-frontend *args:
    cd lean/compiler && lake build --iofail ZkcFrontend ZkcFrontendTools ZkcFrontendTests zkc-syntax zkc-check zkc-frontend-tests
    cd lean/compiler && lake exe zkc-frontend-tests {{args}}
    @if [ "$#" -eq 0 ]; then cd lean/compiler && python3 scripts/test_written_goals.py; fi

# Print every admitted example root as a Lean module in which the kernel elaborates the program, compare each with its source, read a fixture back, and refuse four controls.
test-packages:
    cd lean/compiler && lake build --iofail Zkc.Frontend.Written.Package ZkcKernel Zkc.Tests.Frontend.PrintedPackageSupport Zkc.Tests.Frontend.PrintedFixtureCoverage zkc-printed-packages
    cd lean/compiler && lake exe zkc-printed-packages

# Export the written knowledge claim and kernel-check the returning fork and source mutations.
test-written-knowledge:
    cd lean/compiler && lake build --iofail zkc-knowledge Zkc.Tools.Audit
    cd lean/formal && lake build --iofail ZkcFormal.Written.GroupReplay ZkcFormal.Written.FiniteModel ZkcFormalTools.Policy
    cd lean/formal && lake env python3 checks/written_knowledge.py

# Run the full validation suite across compiler (including full test-library audit), frontend, printed packages, formal proofs, interactive certificates and written knowledge.
test-all:
    just check
    cd lean/compiler && lake build --iofail && lake build --iofail ZkcCoreTests ZkcVocabularyTests && lake test
    just audit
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

# Run the checks that need no build: the public tree, the documents, the generated Unicode tables and Lean diagnostic hygiene.
check:
    bash .github/scripts/public-tree-guard.sh
    python3 scripts/check_docs.py --all
    python3 lean/compiler/scripts/generate_unicode_tables.py --check
    python3 scripts/check_lean_hygiene.py

# Check that compiler and formal library imports are minimal under `lake shake` (requires built `.olean`s).
shake-check:
    python3 scripts/check_lean_shake.py

# Run frontend compiler phase benchmarks (`zkc-check bench`), defaulting to Sumcheck and GKR examples.
bench *args:
    @cd lean/compiler && lake build --iofail zkc-check >&2
    @has_file=0; skip_next=0; \
    for arg in "$@"; do \
      if [ "$skip_next" -eq 1 ]; then skip_next=0; continue; fi; \
      case "$arg" in --library|--repeat) skip_next=1 ;; --*) ;; *) has_file=1 ;; esac; \
    done; \
    if [ "$has_file" -eq 1 ]; then \
      ./lean/compiler/.lake/build/bin/zkc-check bench --library libraries --library examples --library examples/support "$@"; \
    else \
      ./lean/compiler/.lake/build/bin/zkc-check bench --library libraries --library examples --library examples/support "$@" examples/sumcheck_example.zkc examples/gkr_example.zkc; \
    fi

# Analyze Lean module import depth, rebuild blast radius, and `.olean` sizes (pass `--profile-module <Mod>` for live timings).
profile-build *args:
    @python3 scripts/profile_build.py {{args}}
