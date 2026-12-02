import Std.Sync.Mutex
import Zkc.Tools.TestRunner
import ZkcFormalTests.OccurrenceDepth
import ZkcFormalTests.WrittenStaticControls
import ZkcFormalTools.Checks.AuditCharge
import ZkcFormalTools.Checks.WrittenCharge
import ZkcFormalTools.Checks.ProofArguments
import ZkcFormalTools.Checks.GoalClause
import ZkcFormalTools.Checks.GoalClaim
import ZkcFormalTools.Checks.WrittenModel
import ZkcFormalTools.Checks.GoalStatement
import ZkcFormalTools.Checks.WrittenDecisions
import ZkcFormalTools.Checks.WrittenPublish
import ZkcFormalTools.Checks.WrittenViews
import ZkcFormalTools.Checks.WrittenFees
import ZkcFormalTools.Checks.WrittenBoundGuard
import ZkcFormalTools.Checks.CallContract
import ZkcFormalTools.Checks.ProgramForms
import ZkcFormalTools.Checks.FormProof
import ZkcFormalTools.Checks.CountCharge
import ZkcFormalTools.Checks.FreivaldsCharge
import ZkcFormalTools.Checks.GuessCharge
import ZkcFormalTools.Checks.EitherCharge
import ZkcFormalTools.Checks.TwiceCharge
import ZkcFormalTools.Checks.OutsideReading
import ZkcFormalTools.Checks.FixedTableSampling
import ZkcFormalTools.Checks.Judgment

/-!
# Unified formal check driver (`zkc-formal-checks`)

Runs all written-subject and charge checks in compiled native code, batching every accepted
proof module into one shared `lake comparator` invocation at the end.

Usage: `lake exe zkc-formal-checks [--filter <substr>]... [--no-comparator] [--jobs <n>] [--list]`
-/

namespace ZkcFormalTools.Checks.Main

open ZkcFormalTests.WrittenSubject
open Zkc.Tools.TestRunner

private structure Entry where
  name : String
  /-- Whether this check can run concurrently inside the parallel `SubjectProject` pool.
  Fast pure-IO checks run first sequentially; `OutsideReading` runs alone so its
  `accepted.txt` integrity check observes no concurrent writer. -/
  parallel : Bool
  /-- Whether this check honors `ZKC_WORK` to preserve its work folder. When `ZKC_WORK` is set,
  the driver allocates a dedicated `ZKC_WORK/<name>` subdirectory for each such check so parallel
  workers never collide on `ZKC_WORK/project`. -/
  usesWork : Bool := false
  action : Context → IO Unit

private def registry : Array Entry := #[
  -- Fast in-memory checks (compiled native code, no Lake subprocesses)
  { name := "AuditCharge", parallel := false, action := fun _ => AuditCharge.main },
  { name := "WrittenCharge", parallel := false, action := fun _ => WrittenCharge.main },
  { name := "ProofArguments", parallel := false, action := fun _ => ProofArguments.main },
  { name := "GoalClause", parallel := false, action := fun _ => GoalClause.main },
  { name := "FreivaldsCharge", parallel := false, action := fun _ => FreivaldsCharge.main },
  { name := "GuessCharge", parallel := false, action := fun _ => GuessCharge.main },
  { name := "EitherCharge", parallel := false, action := fun _ => EitherCharge.main },
  { name := "TwiceCharge", parallel := false, action := fun _ => TwiceCharge.main },
  { name := "FixedTableSampling", parallel := false, action := fun _ => FixedTableSampling.main },
  -- Bare confinement & comparator control suite (asserts `accepted.txt` is unmodified while running)
  { name := "OutsideReading", parallel := false, action := fun ctx => OutsideReading.runWith ctx },
  -- Heavy SubjectProject checks ordered longest-first (disjoint temp directories; safe concurrently)
  { name := "WrittenPublish", parallel := true, action := fun ctx => WrittenPublish.runWith ctx },
  { name := "WrittenFees", parallel := true, usesWork := true, action := fun ctx => WrittenFees.runWith ctx },
  { name := "GoalStatement", parallel := true, action := fun ctx => GoalStatement.runWith ctx },
  { name := "WrittenViews", parallel := true, usesWork := true, action := fun ctx => WrittenViews.runWith ctx },
  { name := "WrittenDecisions", parallel := true, action := fun ctx => WrittenDecisions.runWith ctx },
  { name := "ProgramForms", parallel := true, usesWork := true, action := fun ctx => ProgramForms.runWith ctx },
  { name := "FormProof", parallel := true, usesWork := true, action := fun ctx => FormProof.runWith ctx },
  { name := "CallContract", parallel := true, usesWork := true, action := fun ctx => CallContract.runWith ctx },
  { name := "WrittenBoundGuard", parallel := true, action := fun ctx => WrittenBoundGuard.runWith ctx },
  { name := "CountCharge", parallel := true, action := fun ctx => CountCharge.runWith ctx },
  { name := "WrittenModel", parallel := true, action := fun ctx => WrittenModel.runWith ctx },
  { name := "GoalClaim", parallel := true, action := fun ctx => GoalClaim.runWith ctx }
]

private def parseExtraFlag (_noComparator : Bool) :
    List String → Option (Except String (Bool × List String))
  | "--no-comparator" :: rest => some (.ok (true, rest))
  | _ => none

private def runOne (entry : Entry) (ctx : Context) : IO TimedResult :=
  runTimed entry.name (entry.action ctx)

private def printCheckResult (res : TimedResult) : IO Unit :=
  match res.error? with
  | none => IO.println s!"[check] {res.name}: ok ({formatSeconds res.durationMs})"
  | some err => IO.eprintln s!"[check] {res.name}: FAILED ({formatSeconds res.durationMs})\n{err}"

private def resolveWorkBase : IO (Option System.FilePath) := do
  match ← IO.getEnv "ZKC_WORK" with
  | some raw =>
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then return none
    return some (System.FilePath.mk trimmed)
  | none => return none

private def ctxFor (base : Context) (workBase? : Option System.FilePath) (entry : Entry) : Context :=
  if entry.usesWork then
    { base with work? := workBase?.map (· / entry.name) }
  else
    base

def run (args : List String) : IO UInt32 := do
  let (opts, noComparator) ← match parseArgsWith { allowJobs := true } false parseExtraFlag args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"{msg}\nusage: zkc-formal-checks [--filter <substr>]... [--no-comparator] [--jobs <n>] [--list]"
      return 2
  let selected := filterByName opts.filters (·.name) registry
  if opts.listOnly then
    printList (selected.map (·.name))
    return 0
  if selected.isEmpty then
    IO.eprintln "zkc-formal-checks: no checks matched the given --filter arguments"
    return 2
  let workBase? ← resolveWorkBase
  if let some base := workBase? then
    for entry in selected do
      if entry.usesWork then
        let projDir := base / entry.name / "project"
        if ← projDir.pathExists then
          IO.eprintln s!"zkc-formal-checks: ZKC_WORK directory already contains a project: {projDir}"
          return 2
    for entry in selected do
      if entry.usesWork then
        IO.FS.createDirAll (base / entry.name)
  let totalStart ← IO.monoMsNow
  let sequential := selected.filter (!·.parallel)
  let parallel := selected.filter (·.parallel)
  let workers ← resolveJobs opts.jobs (some "ZKC_FORMAL_JOBS") 6
  let paranoid := (← IO.getEnv "ZKC_PARANOID").isSome
  let needsTrusted := !parallel.isEmpty ||
    (!noComparator && selected.any (·.name == "OutsideReading"))
  let trustedLeanPath? ←
    if needsTrusted then
      let formal ← ZkcFormalTests.SubjectProject.formalPackage
      pure (some (← ZkcFormalTests.SubjectProject.trustedFormalLeanPath formal))
    else
      pure none
  let exitCode ← IO.FS.withTempDir fun shared => do
    let sharedLock ← Std.Mutex.new ()
    let baseCtx : Context := {
      project := { trustedLeanPath? }
      shared? := some { dir := shared, lock := sharedLock }
    }
    let mut results : Array TimedResult := #[]
    for entry in sequential do
      let res ← runOne entry (ctxFor baseCtx workBase? entry)
      results := results.push res
      printCheckResult res
    if !parallel.isEmpty then
      let count := min (max 1 workers) parallel.size
      let cores ← hardwareCores
      let workerBaseCtx : Context :=
        if count <= 1 then baseCtx
        else { baseCtx with project := { baseCtx.project with lakeJobs? := some (max 2 (cores / count)) } }
      let raw ← runPool count parallel
        (fun entry => runOne entry (ctxFor workerBaseCtx workBase? entry))
        (fun idx outcome => do
          let fallbackName := (parallel[idx]?.map (·.name)).getD "<unknown>"
          let res := match outcome with
            | .ok r => r
            | .error err => { name := fallbackName, durationMs := 0, error? := some (toString err) }
          printCheckResult res)
      for h : idx in [:raw.size] do
        let fallbackName := (parallel[idx]?.map (·.name)).getD "<unknown>"
        let res := match raw[idx] with
          | .ok r => r
          | .error err => { name := fallbackName, durationMs := 0, error? := some (toString err) }
        results := results.push res
    let failures := results.filter (·.error?.isSome)
    if !failures.isEmpty then
      IO.eprintln s!"zkc-formal-checks: {failures.size} of {results.size} checks failed"
      return (1 : UInt32)
    let (pairs, _) ← accepted shared
    if !noComparator && !pairs.isEmpty then
      let jStart ← IO.monoMsNow
      Judgment.run shared paranoid baseCtx.project
      IO.println s!"[check] Judgment ({pairs.length} pairs): ok ({formatSeconds ((← IO.monoMsNow) - jStart)})"
    else if noComparator && !pairs.isEmpty then
      IO.println s!"[check] Judgment skipped (--no-comparator; {pairs.length} accepted pairs collected)"
    IO.println s!"zkc-formal-checks: {results.size} checks passed in {formatSeconds ((← IO.monoMsNow) - totalStart)}"
    return (0 : UInt32)
  return exitCode

end ZkcFormalTools.Checks.Main

def main (args : List String) : IO UInt32 :=
  ZkcFormalTools.Checks.Main.run args
