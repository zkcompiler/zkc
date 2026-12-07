# Development

## Prerequisites

- [elan](https://github.com/leanprover/elan), which installs the Lean toolchain that
  `lean/compiler/lean-toolchain` names; the formal package names the same toolchain.
- [just](https://github.com/casey/just), which runs the commands below.
- Python 3 for the document checker and Unicode table generator. These scripts use the standard library.

## Layout

| Path | Content |
|---|---|
| `lean/compiler/` | the Lake package of the compiler: the core (`Zkc/Core`), the vocabulary (`Zkc/Vocabulary`), the subject (`Zkc/Subject`), the frontend (`Zkc/Frontend`), their tests (`Zkc/Tests`) and tools (`Zkc/Tools`) |
| `lean/formal/` | the Lake package of statements and proofs over the meaning of the core; it requires `../compiler`. Its modules have roots of their own: the library (`ZkcFormal`), its tests (`ZkcFormalTests`) and its tools (`ZkcFormalTools`) |
| `language/` | the reference of the source language and its conformance tests |
| `libraries/zkc/` | the library of the source language, in source |
| `examples/` | worked programs |
| `docs/` | the status, this guide and the specification of the core language |
| `scripts/check_docs.py` | the document checker |
| `.github/` | the contribution guide, the pull request template and CI |

A module root belongs to one package: the compiler package has `Zkc`, the formal package the three above. Lean finds a module by name through the folder of its first name component, so a tool that takes module names (`leanchecker`, `leanexport`, `lake check`, `lake comparator`) finds the modules of both packages.

Lake writes the outputs of each package to its `.lake/` directory, which git ignores.
Both packages pin Lean 4.36.0. See the [toolchain guide](lean-toolchain.md) for its trust boundary,
feature choices and upgrade checks. Rebuild artifacts for the exact toolchain; do not reuse
4.35 `.olean` files.

The default targets build the core, vocabulary, subject library and audit. `just test` builds the kernel-checked core and vocabulary witnesses (`ZkcCoreTests`, `ZkcVocabularyTests`), runs the native finite-model test driver (`zkc-core-tests`), and runs the compiler audit; `just audit` performs the full 5-library kernel replay. The separate
interactive suite checks selected source protocols through admission and replays their formal
proofs. The formal package builds its public root and test modules with the pinned Mathlib and VCVio dependencies. The historical receipt suite is preserved with its original Core revision.

## Commands

Run every command from the root of the repository.

| Command | What it does |
|---|---|
| `just` | lists the recipes |
| `just build` | `lake build --iofail` in `lean/compiler`: the package default targets (core, vocabulary, subject library and audit) |
| `just test` | build the compiler package together with `ZkcCoreTests`, `ZkcVocabularyTests`, and `zkc-core-tests`, run `lake test`, then `lake exe zkc-audit --no-test-replay` (full 5-library coverage, axiom and native-attribute audit with core/vocabulary/subject kernel replay) |
| `just test-interactive` | build the interactive formal modules and run `zkc-interactive-checks` (supports `--filter` and `--list`): emitted source protocol certificates, world-observation projection, the run of a scheme of the examples as the frontend deploys it (prover and verifier under its lines), and kernel replay of the interactive library and controls |
| `just test-frontend` | build the three frontend libraries and driver, run `zkc-frontend-tests` in parallel across suites (supports `--filter`, `--list`, `--jobs`, `--timing`, `--json`), then run written-goal CLI checks unless `--list`, `--filter`, or `--json` is passed |
| `just test-packages` | print every admitted root of eight examples as a Lean module in which the kernel elaborates the program by names, compare that program with what the frontend gave to admission, read a fixture with every constructor back, and refuse four controls |
| `just test-written-knowledge` | compile both Schnorr and Chaum–Pedersen written clauses, check admission and extraction, consume the public theorems, replay their project imports, and test permitted forks, source mutations and diagnostics |
| `just test-written-charge` | build and run the unified formal checks driver (`zkc-formal-checks`) over source charges, goal clauses, direct publications, comparator controls and fixed-table sampling, then replay the charge issuer. Generated modules build and export under `bwrap` (bubblewrap) |
| `just test-formal` | build and audit the formal library, its tests (including static compile-time controls) and the charge issuer together, then run the unified formal checks driver |
| `just test-all` | full milestone validation gate: `just check`, `lake test`, full 5-library `just audit`, `just test-frontend`, `just test-packages`, `just test-formal`, `just test-interactive`, `just test-written-knowledge` and `just shake-check` |
| `just audit-libs` | `lake exe zkc-audit --libs-only` in `lean/compiler`: compiler module coverage, library-only kernel replay of the core, vocabulary and subject library, and all 22 negative controls |
| `just audit` | build `ZkcCoreTests`, `ZkcVocabularyTests` and `zkc-audit`, then run `lake exe zkc-audit`: compiler module coverage and the full audit of the core, vocabulary, subject library, and core and vocabulary tests |
| `just check` | the checks that need no build: `bash .github/scripts/public-tree-guard.sh`, `python3 scripts/check_docs.py --all`, `python3 lean/compiler/scripts/generate_unicode_tables.py --check`, and `python3 scripts/check_lean_hygiene.py` |
| `just shake-check` | check that compiler (`Zkc.Core`, `Zkc.Vocabulary`, `Zkc.Subject`, `Zkc.Kernel`, `Zkc.Frontend`) and formal (`ZkcFormal`) library imports stay minimal under `lake shake` (requires built `.olean`s) |
| `just bench` | build `zkc-check` and benchmark each frontend compiler phase linearly end-to-end (`read and parse`, `load libraries`, `assemble`, `resolve`, `instantiate`, `type`, `emit and admit`; supports `--library`, `--repeat <n>`, and `--json`) |
| `just profile-build` | run `scripts/profile_build.py` to report Lean module critical-path depth (all vs public), Lake 5 rebuild blast radius (public vs private edits), `.olean`/`.olean.private`/`.olean.server` sizes, and optional per-module `lean -Dprofiler=true` timings |

Every recipe builds its Lean libraries with Lake's `--iofail`, under which a module that logs anything fails
the build. Lake keeps what a module logs and replays it whenever a module that imports it is
built or opened, so a module that prints (a `#print axioms` left after a theorem, a line that
a test writes when it passes) puts those lines into every later build and every editor
session. The rule reaches the pinned dependencies too: a change of a pin that brings in a
module which logs fails the recipe on a module outside this repository. `just check` also runs `scripts/check_lean_hygiene.py` across every target declared in both
`lakefile.toml` files to catch stray `#print`, `#check`, `#reduce`, `dbg_trace`,
`set_option trace.*`/`profiler*`, compile-time `logInfo` inside `run_cmd`/`run_meta`, or
non-test `#eval` commands outside `#guard_msgs` before a build can cache them.

Both Lake packages set `restoreAllArtifacts = true`, and `justfile` enables Lake's local
content-addressed artifact cache (`LAKE_ARTIFACT_CACHE=true`, `LAKE_RESTORE_ARTIFACTS=true`) by
default so unchanged compilation outputs are shared across worktrees and branch switches while
keeping `.olean` and `.olean.private` materialized under `.lake/build/lib/lean` for audits and
exports. Sandboxed subject projects (`SubjectProject`) and generated `written_knowledge` check
projects explicitly set `LAKE_ARTIFACT_CACHE=false`, `LAKE_RESTORE_ARTIFACTS=false`, and
`LAKE_CACHE_DIR=""` so ephemeral and `bwrap` builds perform no shared-cache I/O. Set
`LAKE_CACHE_DIR` to a directory on the same filesystem as your worktrees for zero-copy hardlink
restores. Pass `LAKE_ARTIFACT_CACHE=false` to disable artifact caching; setting `LAKE_CACHE_DIR=""`
alone redirects Lake 5's cache to package-local `.lake/cache` rather than disabling it, so combine
both (`LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR=""`) for a completely isolated rebuild.

Lake builds incrementally, so `just build` after a change rebuilds only the modules that the
change affects. Use `just test` for routine compiler iteration (it runs `ZkcCoreTests`, `ZkcVocabularyTests` and the library-only kernel audit); use `just audit` or `just test-all` for full test-library kernel replay and milestone merges. For targeted formal checks during development, run `lake exe zkc-formal-checks --filter <substr> [--no-comparator]` from `lean/formal` (or `lake lean checks/<Check>.lean` for a single shim). Run `just test` and `just test-interactive` for changes that cross the compiler and interactive proof boundary. Include `just test-packages` when a change affects the Core program, admission, emission, the printed package, the keys of the standard vocabulary or the parameters of a project primitive: no other recipe and no CI job checks that the fixture of the printer holds every constructor. Include `just test-written-knowledge` when a change affects generated claims, their source types, role projection or shared proof rules.

### Environment variables

| Variable | Consumer | Default / Effect |
|---|---|---|
| `ZKC_JOBS` | All `TestRunner`-based drivers | Global worker-count fallback when `--jobs` and driver-specific `ZKC_*_JOBS` are unset |
| `ZKC_AUDIT_JOBS` | `zkc-audit` | Parallel Phase 2 kernel-replay workers (default `min 16 cores`) |
| `ZKC_CORE_TEST_JOBS` | `zkc-core-tests` | Parallel native Core execution test suite workers (default `min 8 cores`) |
| `ZKC_FRONTEND_JOBS` | `zkc-frontend-tests` | Parallel frontend test suite workers (default `min 8 cores`) |
| `ZKC_PACKAGE_JOBS` | `zkc-printed-packages` | Parallel printed-package workers |
| `ZKC_GOAL_JOBS` | `test_written_goals.py` | Parallel written-goal CLI check workers |
| `ZKC_FORMAL_JOBS` | `zkc-formal-checks` | Parallel `SubjectProject` check workers (default `min 6 cores`) |
| `ZKC_LAKE_JOBS` | `SubjectProject` | Per-check `LEAN_NUM_THREADS` cap inside confined builds (default `max 2 (cores / workers)` during parallel pool) |
| `ZKC_KNOWLEDGE_JOBS` | `written_knowledge.py` | Parallel written-knowledge workers |
| `ZKC_TIMES` | `zkc-audit`, `SubjectProject` | When set, prints phase, hotspot, `lake`, `leanexport`, and `lake comparator` timings to stderr |
| `ZKC_PARANOID` | `zkc-formal-checks`, `Judgment` | When set, runs every bundled kernel via `lake comparator --paranoid` |
| `ZKC_WORK` | `zkc-formal-checks`, check shims | Preserves generated subject projects for `WrittenViews`, `WrittenFees`, `CallContract`, `ProgramForms`, and `FormProof`; `zkc-formal-checks` isolates each check under `ZKC_WORK/<CheckName>` |
| `ZKC_SUBJECTS` | standalone check shims, `Judgment` | Shared folder for collecting accepted subject pairs across standalone `lake lean checks/<Check>.lean` runs |
| `LAKE_ARTIFACT_CACHE` | `justfile` / Lake | Enable content-addressed artifact caching (`true` by default in `justfile`; set `false` to disable) |
| `LAKE_RESTORE_ARTIFACTS` | `justfile` / Lake | Materialize `.olean`/`.olean.private` from cache (`true` by default in `justfile`) |
| `LAKE_CACHE_DIR` | Lake | Shared artifact cache directory (place on the same filesystem as worktrees for hardlink restores; `""` alone redirects to package-local `.lake/cache`) |

### The tests

`lake test` in `lean/compiler` builds `ZkcCoreTests` and `ZkcVocabularyTests` (checking every
mathematical witness in the kernel), compiles `ZkcCoreExecTests` (including compile-time
exhaustiveness checks), and runs `zkc-core-tests` natively in parallel (supporting `--list`,
`--filter`, `--jobs`, `--timing`, `--json`). For a focused change, build the affected module first.
After the change stabilizes, `just test` also performs the audit.

The frontend driver runs under `just test-frontend`. It checks source rules and locations,
admission of emitted packages, formatting and independent conformance cases. It counts passes,
known failures and failures separately. A new failure or an entry whose diagnostic has
disappeared fails the recipe. See the
[frontend guide](../lean/compiler/Zkc/Frontend/README.md).

### Lean proof tools

Use [Lean Beam](https://github.com/leanprover/lean-beam) for Lean search, navigation,
diagnostics, proof experiments and profiling. Routine navigation and proof work should stay in
the same Beam workspace.

Lean 4.36 bundles Beam on Linux and macOS. It is an optional development tool, with no dependency
or import in the compiler package. Register the selected toolchain's `bin/lean-beam-mcp` with the
agent client and install the matching official Beam skill and its references; the
[setup guide](https://github.com/leanprover/lean-beam/blob/10c7238efd7915bba2a7cca951c32b8485b8fa2e/docs/SETUP.md)
covers both. One bundled server serves projects using its containing Lean installation. Match
the tool to the package's pin; do not change a project's toolchain merely to use Beam. If MCP
is not loaded, the matching Beam CLI is another entry point.

Use the `lean-beam` skill for tool operation.

Beam provides name search (`lean_workspace_symbols`), file structure (`lean_document_symbols`),
type information (`lean_hover`), definition and reference lookup, as well as proof-state inspection
and speculative execution.

Every Beam request identifies the Lake package root, such as the absolute path to `lean/compiler`,
through `workspace.root`. After a source edit, use the version returned by `lean_update` or
`lean_sync`; positions are zero-based UTF-16 coordinates.
Prefer independent `lean_run_at` attempts for small candidates. Retain a handle when candidates
share substantial preparation, release unused handles, and reacquire them after edits.
For a changed dependency, sync and save that module before refreshing its importer.
`lean_save` writes a development checkpoint from the server state; it does not edit source.

Use one artifact-producing workflow at a time per package. Before an external build, drop the
affected Beam workspace (or stop its CLI session) and confirm cleanup. Recreate Beam after
external artifact changes. Do not stop another session's processes.

A successful tactic attempt can still leave goals, and a checkpoint-ready file can contain
`sorry` warnings. After proof edits stabilize, run the affected compilation and the audit below.
Beam does not replace either acceptance check.

### The audit

`just audit`, also run by `just test-all`, checks that every Lean source file under
`lean/compiler/Zkc` is selected by exactly one whole library target. It reads the module
list from Lake for each library declared by the compiler package. The audit also checks
the core, vocabulary, subject library, and core and vocabulary tests. `just test` runs
`lake exe zkc-audit --no-test-replay`, which checks coverage, axioms, native attributes and
loaded test files across all five libraries while replaying the core, vocabulary and subject
library. `just audit-libs` (`lake exe zkc-audit --libs-only`) runs the same coverage check,
all 22 negative controls, and kernel replay of the three shipped libraries without requiring
the test libraries to be built.

- Every logical declaration is replayed through Lean's kernel, including its project import
  closure and proof-divergent duplicate theorem copies across modules. Only Lean's own libraries
  are taken as built; unsafe declarations and compiled partial-definition code are outside kernel
  replay.
- The dependency closure uses only `propext`, `Quot.sound` and `Classical.choice`, with no
  `sorryAx`, checking every module copy of duplicate declarations. The list is one for the
  repository (`Zkc.Tools.Audit.allowedAxioms`): both audits read it, and so do the checks that
  read Lean's report of the axioms of a theorem. Explicit hypotheses of a theorem remain
  hypotheses.
- No definition of a library that a proof makes the kernel evaluate reaches `Classical.choice`
  through definitions. The roots are read from the proofs: the proposition and the instance of
  each decision, and both sides of each equation that a kernel command states
  (`Zkc.Kernel.evaluated`). The same rule is checked on a generated data module where it is
  built, which must also have the kernel evaluate the admission.
- No audited declaration carries `@[extern]`, an unrecognized `@[implemented_by]`, or a counterfeit
  `_unsafe_rec` implementation. Compiler-generated `_unsafe_rec` implementations are verified
  structurally against their `opaque` or safe recursive target. The new constructor-index native
  replacements must match both generated bodies exactly. Their execution remains a compiler
  and runtime trust assumption, and their counts are reported separately.
- The core imports only itself, `Init` and `Std`. The vocabulary may also import the core,
  and the subject library may import both. These libraries are independent of the frontend. Root imports cover every library source file, and every
  test source is built and loaded.

The audit accepts a positive fixture of generated helpers, refuses all 22 negative controls
and fails if any expected result changes. Private declarations are loaded from
`.olean.private`; the controls also check private native attributes. The
[compiler guide](../lean/compiler/README.md#build-test-and-audit) describes the entry points.

The formal audit (`zkc-formal-audit`, run by `lake test` and `just test-formal`) verifies that
every Lean source file under `ZkcFormal`, `ZkcFormalTests` and `ZkcFormalTools` is selected by
exactly one formal library target, and then audits two profiles in one shared run. Both allow
the same axioms as the compiler's audit; they differ in what they take as built and in what a
library may import:

- **Formal profile**: checks `ZkcFormal`, `ZkcFormalTests` and `ZkcFormalTools.DrawCharge`,
  taking Lean and the pinned Mathlib, VCVio
  and PolyFun closures as built while checking for project modules in the upstream closure before
  replay and following proof dependencies through those libraries for axioms. It verifies that
  `ZkcFormal` uses only the core, vocabulary, subject and kernel libraries from the compiler
  package (covering meta imports) and keeps the value and reading apart from the judgment by fees.
- **Interactive profile**: checks `ZkcFormal.Interactive`, `ZkcFormal.ProcessJudgment`,
  `ZkcFormal.WorldObservation` and their mathematical controls with no prebuilt third-party
  packages and exact non-Mathlib import allowlists. Dedicated negative controls verify refusal
  of Mathlib imports and of `ZkcFormal.Written` imports.

Both `lake test` in the formal package and `just test-written-charge` (`zkc-formal-audit --issuers-only`)
check `ZkcFormalTools.DrawCharge` and its project import closure through the kernel; `zkc-interactive-checks`
(`just test-interactive`) and `zkc-formal-audit --interactive-only` run the same interactive
profile from `ZkcFormalTools/Policy.lean`. The focused audit loads controls separately and requires
the private extra axiom and the imported unchecked proof to be refused by their respective rules.
A control also attempts to preload the unchecked module through the prebuilt set and requires the
replay boundary to reject it. See the [formal package guide](../lean/formal/README.md).

### The documents

`python3 scripts/check_docs.py --all` checks the Markdown of the repository: every local link
names a file or directory that exists, every fragment names a heading of the page it points to,
and every page other than `README.md` and `AGENTS.md` is reachable from `README.md` or
`docs/README.md`. Without `--all` it checks only `README.md`, `AGENTS.md` and `docs/`. It does
not fetch external links.

## CI

CI runs on every pull request to `main` and every push to `main`. It runs only the checks that
need no build: the public tree guard, the document checker, the check of the generated
Unicode tables, and the Lean diagnostic hygiene check, the commands of `just check`.
It does not build or test the Lean packages. The author of a change verifies the Lean packages
locally with `just test`, or with the part of it that the change affects, and states the result
in the pull request, as the [contribution guide](../.github/CONTRIBUTING.md) describes.
