# Compiler

The compiler package `zkc_compiler` has no external Lake dependencies. Its default targets build
the core, standard vocabulary, subject library and audit; `just test` and `just audit` also build
and check the core and vocabulary tests. Run `just test-frontend` at the repository root for the
whole frontend build and its driver, or `just test-all` for the full validation suite across all
packages. `just test-interactive` checks selected source entries through emission,
admission and their formal certificates. See [compiler status](../../docs/status.md).

Libraries:

- `ZkcCore` (`Zkc.Core`): the core language, its admission and its theorems
  ([guide](Zkc/Core/README.md)).
- `ZkcVocabulary` (`Zkc.Vocabulary`): the standard vocabulary of the core, its keys and its
  table ([guide](Zkc/Vocabulary/README.md)).
- `ZkcSubject` (`Zkc.Subject`) holds the stored package and its admission evidence, source
  coverage, charge tables and Lean term printers shared by the frontend and formal package.
- `ZkcCoreTests` (`Zkc.Tests.Core`): the kernel-checked mathematical witnesses and core checks,
  audited by `zkc-audit`.
- `ZkcVocabularyTests` (`Zkc.Tests.Vocabulary`): the checks of the vocabulary's table against
  the reference and the conformance cases that a function over the vocabulary expresses, which
  the kernel runs when they are built.
- `ZkcCoreExecTests` (`Zkc.Tests.CoreExec`): computable finite-model execution regressions of
  a scheme's lines, run natively by `zkc-core-tests` under `lake test`.
- `ZkcKernel` (`Zkc.Kernel`): kernel-computation commands used by printed packages.
- `ZkcAuditImportFixture` (`Zkc.Tests.AuditImportFixture`): minimal test fixture imported by the
  audit's import-of-tests control without pulling in `ZkcCoreTests`.
- `ZkcAudit` (`Zkc.Tools.Audit`): the audit of the declarations and the imports of a library,
  with the replay of its declarations through the kernel.
- `ZkcTestRunner` (`Zkc.Tools.TestRunner`): shared CLI argument parsing, worker-pool execution,
  and timing/JSON formatting used by the compiler and formal test drivers.
- `ZkcFrontend`, `ZkcFrontendTools`, `ZkcFrontendTests` (`Zkc.Frontend`, `Zkc.Tools.Frontend`,
  `Zkc.Tests.Frontend`): the lexer, the parser, the checker and the emitter of the source
  language ([guide](Zkc/Frontend/README.md)), the code of its executables and its tests; outside
  the default build.

Executables:

- `zkc-knowledge`: exports the written knowledge claim of an admitted protocol.
- `zkc-core-tests`: the package test driver (`lake test`); builds `ZkcCoreTests` and
  `ZkcVocabularyTests` via `needs`, then runs the native `ZkcCoreExecTests` finite-model suites in
  parallel (supports `--list`, `--filter`, `--jobs`, `--timing`, `--json`).
- `zkc-audit`: exactly one library target for each compiler module and the audit of `ZkcCore`, `ZkcVocabulary`, `ZkcSubject`, `ZkcCoreTests` and
  `ZkcVocabularyTests` (pass `--libs-only` to audit the three non-test libraries and all 22 controls without requiring built tests, or `--no-test-replay` to check all five libraries' axioms, native attributes and file coverage while skipping test kernel replay).
- `zkc-syntax`, `zkc-check`, `zkc-frontend-tests`, `zkc-printed-packages`: the frontend's lexer, parser and canonical
  printer on source files, its checks, its compiled test driver, and the compiled printed-package verifier; outside the default build.

## Build, test and audit

The entry points of the repository are `just build`, `just test` (the build, the core and
vocabulary tests, and the library replay plus test metadata/axiom audit), `just test-all`, `just audit-libs`, `just audit`
and `just check`. In this directory:

```sh
lake build                            # the core, vocabulary, subject library and audit
lake test                             # builds ZkcCoreTests and ZkcVocabularyTests, then runs zkc-core-tests
lake exe zkc-audit --libs-only        # compiler library coverage, then the core, vocabulary and subject audits
lake exe zkc-audit --no-test-replay   # full 5-library coverage/axiom/attribute checks with core/vocabulary/subject replay
lake exe zkc-audit                    # compiler library coverage, then the full core, vocabulary, subject and test replay audits
```

`zkc-audit` compares the files under `Zkc/` with Lake's module list for every compiler library.
It imports the core, vocabulary, subject library, and core and vocabulary tests from their built files and
checks, for every declaration, that its axioms are among `propext`, `Quot.sound` and
`Classical.choice` (the repository's one list, `Zkc.Tools.Audit.allowedAxioms`) and that it
carries no `@[extern]`, no unrecognized `@[implemented_by]`, and no counterfeit `_unsafe_rec` implementation.
It also checks that no definition of a library that a proof makes the kernel evaluate (the
proposition and the instance of a decision, both sides of an equation that a kernel command
states by `Zkc.Kernel.evaluated`) reaches `Classical.choice` through definitions.
Compiler-generated `_unsafe_rec` definitions are structurally verified against their `opaque` or safe
recursive target; the constructor-index replacements generated by Lean 4.36 are accepted
only when their logical and native bodies match the pinned compiler's construction exactly.
These native implementations rely on the compiler/runtime, not a proof of native execution. It replays the declarations of the five libraries
through the kernel, together with every module that they import outside Lean's libraries, on an
environment that takes only Lean's libraries as built, so that a declaration stored without the
kernel's check is refused (including proof-divergent duplicate theorems across modules). The core can import only itself, `Init` and `Std`. The vocabulary can also import the core,
and the subject library can import both. The audit requires each library root to import all
its source files and checks that every test source is built and audited. It prints each library's `partial` definitions, recursive native
implementations and recognized constructor indices, what it replayed and what it took as built.
It exits with 0 only when the libraries pass, the generated-helper positive control passes and
all 22 negative controls are refused by their intended rules. These include private attributes,
counterfeit `_unsafe_rec` implementations, Phase 2-before-Phase 1 ordering, duplicate-theorem
axiom/kernel shadowing, and counterfeit constructor-index bodies/targets. The build also checks ten isolated mutations
of a recognized helper. See the [toolchain guide](../../docs/lean-toolchain.md) for the upgrade's
trust boundary and feature choices.

## Files

- `scripts/generate_unicode_tables.py`: writes `Zkc/Frontend/Syntax/UnicodeData.lean` from the
  Unicode data pinned in [unicode/](unicode/README.md); with `--check`, which `just check` runs, it refuses a
  table that differs.
