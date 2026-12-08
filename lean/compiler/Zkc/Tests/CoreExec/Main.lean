import Zkc.Tools.TestRunner
import Zkc.Tests.CoreExec.Fixtures
import Zkc.Tests.CoreExec.Behavior
import Zkc.Tests.CoreExec.Lines
import Zkc.Tests.CoreExec.LineSamples
import Zkc.Tests.CoreExec.LineIdeal
import Zkc.Tests.CoreExec.LineShapes
import Zkc.Tests.CoreExec.LineResolution
import Zkc.Tests.CoreExec.LineLists
import Zkc.Tests.CoreExec.WhoActs
import Zkc.Tests.CoreExec.LineCarriesExec
import Zkc.Tests.CoreExec.LineLeaves
import Zkc.Tests.CoreExec.LineDraws
import Zkc.Tests.CoreExec.LineCommits
import Zkc.Tests.CoreExec.LineOracles

/-!
Native test driver (`zkc-core-tests`) for Core finite-model execution regressions.

Runs under `lake test` alongside kernel-checked mathematical witnesses (`ZkcCoreTests`,
`ZkcVocabularyTests`), admitting the shared fixtures natively once per invocation and
dispatching all suites across a bounded worker pool via `Zkc.Tools.TestRunner`.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Tools.TestRunner

private structure SuiteEntry where
  name : String
  moduleStem : String
  run : SuiteEnv → Nat × Array String

private def allSuites : Array SuiteEntry := #[
  { name := "behavior", moduleStem := "Behavior", run := runBehaviorSuite },
  { name := "lines", moduleStem := "Lines", run := runLinesSuite },
  { name := "line-samples", moduleStem := "LineSamples", run := runLineSamplesSuite },
  { name := "line-ideal", moduleStem := "LineIdeal", run := runLineIdealSuite },
  { name := "line-shapes", moduleStem := "LineShapes", run := runLineShapesSuite },
  { name := "line-resolution", moduleStem := "LineResolution", run := runLineResolutionSuite },
  { name := "line-lists", moduleStem := "LineLists", run := runLineListsSuite },
  { name := "who-acts", moduleStem := "WhoActs", run := runWhoActsSuite },
  { name := "line-carries-exec", moduleStem := "LineCarriesExec", run := runLineCarriesExecSuite },
  { name := "line-leaves", moduleStem := "LineLeaves", run := runLineLeavesSuite },
  { name := "line-draws", moduleStem := "LineDraws", run := runLineDrawsSuite },
  { name := "line-commits", moduleStem := "LineCommits", run := runLineCommitsSuite },
  { name := "line-oracles", moduleStem := "LineOracles", run := runLineOraclesSuite }
]

private def supportStems : Array String := #["Fixtures", "LineHelpers", "Main"]

private def usage : String :=
  "usage: zkc-core-tests [--list] [--filter <substring>]... [--jobs <n>] [--timing] [--json]"

/-- Locate `Zkc/Tests/CoreExec` relative to the executable path (independent of CWD). -/
private def findCoreExecDir : IO (Option System.FilePath) := do
  let mut cur : Option System.FilePath := (← IO.appPath).parent
  for _ in [:8] do
    match cur with
    | none => break
    | some dir =>
      let candidate := dir / "Zkc" / "Tests" / "CoreExec"
      if ← candidate.isDir then
        return some candidate
      cur := dir.parent
  for fallback in #[System.FilePath.mk "Zkc/Tests/CoreExec",
      System.FilePath.mk "lean/compiler/Zkc/Tests/CoreExec"] do
    if ← fallback.isDir then
      return some fallback
  return none

private partial def collectLeanStems (base : System.FilePath) (prefixPath : String := "") :
    IO (Array String) := do
  let mut out : Array String := #[]
  for entry in ← base.readDir do
    let name := entry.fileName
    let full := entry.path
    if ← full.isDir then
      let subPrefix := if prefixPath.isEmpty then name else s!"{prefixPath}.{name}"
      out := out ++ (← collectLeanStems full subPrefix)
    else if name.endsWith ".lean" then
      let stem := (name.dropEnd 5).toString
      let qualified := if prefixPath.isEmpty then stem else s!"{prefixPath}.{stem}"
      out := out.push qualified
  return out

/-- Verify every `.lean` module under `Zkc/Tests/CoreExec/` is registered in `allSuites` or
explicitly listed in `supportStems`, so new execution suites cannot silently escape `lake test`. -/
private def checkCoreExecCoverage : IO Unit := do
  let some dir ← findCoreExecDir
    | throw <| IO.userError
        "zkc-core-tests: could not locate Zkc/Tests/CoreExec directory for coverage check"
  let known := supportStems ++ allSuites.map (·.moduleStem)
  let found ← collectLeanStems dir
  let missing := found.filter fun stem => !known.contains stem
  unless missing.isEmpty do
    throw <| IO.userError
      s!"zkc-core-tests: unregistered modules in Zkc/Tests/CoreExec: {", ".intercalate missing.toList}"

private structure SuiteOutcome where
  name : String
  passed : Nat
  failures : Array String
  durationMs : Nat
  deriving Inhabited

private def renderJsonReport (outcomes : Array SuiteOutcome) (setupMs wallMs cpuMs jobs : Nat) :
    String :=
  let totalPassed := outcomes.foldl (fun acc o => acc + o.passed) 0
  let totalFailed := outcomes.foldl (fun acc o => acc + o.failures.size) 0
  let suiteEntries := outcomes.toList.map fun o =>
    let fails := o.failures.toList.map jsonEscape
    s!"\{\"name\": {jsonEscape o.name}, \"passed\": {o.passed}, \"failed\": {o.failures.size}, " ++
    s!"\"durationMs\": {o.durationMs}, \"failures\": [{", ".intercalate fails}]}"
  s!"\{\"setupMs\": {setupMs}, \"wallMs\": {wallMs}, \"cpuMs\": {cpuMs}, \"jobs\": {jobs}, " ++
  s!"\"passed\": {totalPassed}, \"failed\": {totalFailed}, " ++
  s!"\"suites\": [{", ".intercalate suiteEntries}]}"

def runMain (args : List String) : IO UInt32 := do
  let opts ← match parseArgs { allowJobs := true, allowTiming := true, allowJson := true } args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      IO.eprintln usage
      return 2
  let selected := filterByName opts.filters (·.name) allSuites
  if opts.listOnly then
    printList (selected.map (·.name)) opts.json
    return 0
  if selected.isEmpty then
    IO.eprintln "zkc-core-tests: no suites matched the given --filter arguments"
    return 2
  checkCoreExecCoverage
  let wallStart ← IO.monoMsNow
  let setupStart ← IO.monoMsNow
  let env ← SuiteEnv.build
  let setupMs := (← IO.monoMsNow) - setupStart
  let jobs ← resolveJobs opts.jobs (some "ZKC_CORE_TEST_JOBS") 8
  let outcomes ← runPoolOrThrow jobs selected fun entry => do
    let t0 ← IO.monoMsNow
    let (passed, failures) := entry.run env
    let dt := (← IO.monoMsNow) - t0
    pure { name := entry.name, passed, failures, durationMs := dt }
  let wallMs := (← IO.monoMsNow) - wallStart
  let cpuMs := outcomes.foldl (fun acc o => acc + o.durationMs) 0
  let totalPassed := outcomes.foldl (fun acc o => acc + o.passed) 0
  let totalFailed := outcomes.foldl (fun acc o => acc + o.failures.size) 0
  if opts.json then
    IO.println (renderJsonReport outcomes setupMs wallMs cpuMs jobs)
  else
    for o in outcomes do
      let timingStr := if opts.timing then s!" ({o.durationMs}ms)" else ""
      if o.failures.isEmpty then
        IO.println s!"{o.name}: {o.passed} passed{timingStr}"
      else
        IO.println s!"{o.name}: {o.passed} passed, {o.failures.size} failed{timingStr}"
        for msg in o.failures do
          IO.println s!"  FAIL {msg}"
    if opts.timing then
      IO.println s!"timing: setup {setupMs}ms, wall {wallMs}ms, cpu {cpuMs}ms, jobs {jobs}"
    IO.println s!"total: {totalPassed} checks passed, {totalFailed} failed"
  return if totalFailed == 0 then 0 else 1

end Zkc.Core.Tests.CoreExec

def main (args : List String) : IO UInt32 :=
  Zkc.Core.Tests.CoreExec.runMain args
