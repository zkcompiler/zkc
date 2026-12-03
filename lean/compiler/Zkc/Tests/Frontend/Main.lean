import Zkc.Tests.Frontend
import Zkc.Tools.Audit
import Zkc.Tools.Frontend
import Zkc.Tools.TestRunner

/-!
# Source language tests

The driver checks source programs against the language tables, libraries and worked examples.
-/

open Zkc.Tests.Frontend
open Zkc.Tools.TestRunner

def usage : String :=
  "usage: zkc-frontend-tests [--filter <substr>]... [--list] [--jobs <n>] [--timing] [--json]
the driver reads ../../language, ../../libraries and ../../examples from the directory of the package"

/-- The directories of the repository, from the directory of the package. -/
def repository : Repository :=
  { language := "../../language", libraries := "../../libraries", examples := "../../examples" }

/-- What the driver reads that is missing, each as a line. -/
def missingInputs (repository : Repository) : IO (Array String) := do
  let mut missing := #[]
  for (path, what) in [(repository.language / "LANGUAGE.md", "the reference of the language"),
      (repository.conformance, "the conformance tests"),
      (repository.independent / "expectations.json", "the independent conformance suite"),
      (repository.libraries, "the library in source"),
      (repository.examples, "the worked programs")] do
    unless ← path.pathExists do missing := missing.push s!"{path} is not found: {what}"
  return missing

/-- A frontend library imports all its modules except the independently invoked commands
and checks. Those define separate Lean declarations named `main`. -/
def checkLibraryImports : IO Unit := do
  let libraries : Array (Lean.Name × Array Lean.Name) := #[
    (`Zkc.Frontend, #[]),
    (`Zkc.Tools.Frontend, #[`Zkc.Tools.Frontend.Main, `Zkc.Tools.Frontend.CheckMain]),
    (`Zkc.Tests.Frontend, #[`Zkc.Tests.Frontend.Main, `Zkc.Tests.Frontend.PrintedPackages])]
  Lean.initSearchPath (← Lean.findSysroot) [".lake/build/lib/lean"]
  let imports := libraries.map fun (root, _) => ({module := root} : Lean.Import)
  let env ← Lean.importModules imports {} (loadExts := false) (level := .private)
  for (root, commands) in libraries do
    let imported := Zkc.Tools.Audit.importClosure env #[root]
    for file in ← Zkc.Tools.Audit.libraryFiles "." root do
      unless imported.contains file || commands.contains file do
        throw (IO.userError s!"{root} does not import {file}")

def knownFailures : List KnownFailure := []

/-- Registered frontend suites with relative dispatch weights (heavier suites start first under
parallel execution while results are always reported in this exact registration order). -/
def frontendSuites (fixtures : SharedFixtures) : List (String × Nat × TestM Unit) := [
  ("protocol emission", 2, ProtocolEmission.suite "../.."),
  ("scheme deployment", 4, SchemeDeployment.suite "../.."),
  ("protocol views", 1, ProtocolViews.suite),
  ("rules of §3 and §5", 2, ruleCaseSuite),
  ("contextual words", 1, contextualWordSuite),
  ("bytes", 1, byteSuite),
  ("precedence", 1, precedenceSuite),
  ("spellings", 1, spellingSuite),
  ("printer", 1, printerSuite),
  ("generated program", 8, generatedSuite (some fixtures.generatedParsed.get)),
  ("names", 1, nameCaseSuite),
  ("oracle names", 1, oracleNamesSuite),
  ("instances", 1, instanceCaseSuite),
  ("typing", 1, typingCaseSuite),
  ("written statements for primitive bindings", 1, writtenPrimitiveSuite),
  ("session", 1, sessionSuite),
  ("libraries/ and examples/", 2, corpusSuite repository),
  ("formatting keeps a program", 2, formatCaseSuite repository (some fixtures)),
  ("formatting keeps a program: libraries/ and examples/", 7, corpusFormattingSuite repository (some fixtures)),
  ("formatting keeps a program: conformance tests tagged `fmt`", 1, formatTaggedSuite repository (some fixtures)),
  ("formatting keeps a program: independent conformance", 3, independentFormattingSuite repository (some fixtures)),
  ("conformance", 4, conformanceSuite repository (some fixtures)),
  ("names: conformance of layer A", 3, conformanceNamesSuite repository (some fixtures)),
  ("names: libraries/", 2, libraryNamesSuite repository (some fixtures)),
  ("names: examples/", 2, programNamesSuite repository (some fixtures)),
  ("names: generated program", 5, generatedNamesSuite repository (some fixtures)),
  ("instances: conformance of layer A", 4, conformanceInstancesSuite repository (some fixtures)),
  ("instances: libraries/", 2, libraryInstancesSuite repository (some fixtures)),
  ("instances: examples/", 2, programInstancesSuite repository (some fixtures)),
  ("instances: generated program", 6, generatedInstancesSuite repository (some fixtures)),
  ("instances: a `where` that waits", 1, waitingInstanceSuite repository (some fixtures)),
  ("typing: conformance of layer A", 9, conformanceTypingSuite repository (some fixtures)),
  ("typing: libraries/", 3, libraryTypingSuite repository (some fixtures)),
  ("typing: pairing member", 1, pairingMemberSuite repository (some fixtures)),
  ("typing: module formation", 2, memberFormationSuite repository (some fixtures)),
  ("typing: open protocol heads", 2, openProtocolHeadsSuite repository (some fixtures)),
  ("typing: member parameters", 1, memberParameterSuite),
  ("typing: module depth", 1, moduleDepthSuite),
  ("typing: module checks across phases", 1, phasedModuleChecksSuite),
  ("typing: default member roots", 1, defaultMemberRootsSuite),
  ("typing: package layout of defaults", 1, defaultPackageLayoutSuite),
  ("typing: module observations", 1, moduleObservationsSuite),
  ("written: module selection", 2, writtenSelectionReadsSuite repository),
  ("typing: module member rows", 3, memberRowSuite repository),
  ("typing: a body over a module argument", 1, moduleArgumentSuite repository (some fixtures)),
  ("typing: examples/", 3, programTypingSuite repository (some fixtures)),
  ("typing: generated program", 10, generatedTypingSuite repository (some fixtures)),
  ("source conformance", 7, SourceConformance.suite repository (some fixtures)),
  ("independent conformance", 3, independentSuite repository.independent repository.libraries)]

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs { allowJobs := true, allowTiming := true, allowJson := true } args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      IO.eprintln usage
      return 2
  let fixtures ← SharedFixtures.new repository
  let allSuites := frontendSuites fixtures
  let selected := allSuites.filter fun (name, _, _) => matchesFilters opts.filters name
  if opts.listOnly then
    printList (selected.toArray.map Prod.fst) opts.json
    return 0
  let missing ← missingInputs repository
  unless missing.isEmpty do
    for line in missing do IO.eprintln line
    return 2
  if selected.isEmpty then
    IO.eprintln "zkc-frontend-tests: no suites matched the given --filter arguments"
    return 2
  -- Check library import coverage sequentially before parallel suite workers touch global state.
  checkLibraryImports
  let selectedNames := selected.map Prod.fst
  let activeKnown :=
    if opts.filters.isEmpty then knownFailures
    else knownFailures.filter fun entry => selectedNames.contains entry.suite
  let jobs ← resolveJobs opts.jobs (some "ZKC_FRONTEND_JOBS") 8
  let counts ← runWeightedSuitesParallel selected activeKnown {
    jobs, timing := opts.timing, json := opts.json
  }
  unless opts.json do
    IO.println s!"total: {counts.passed} checks passed, {counts.known} known failures, {counts.failed} failed"
  return if counts.failed == 0 then 0 else 1
