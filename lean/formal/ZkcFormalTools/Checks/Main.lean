import Std.Sync.Mutex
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

private structure Entry where
  name : String
  /-- Whether this check can run concurrently inside the parallel `SubjectProject` pool.
  Fast pure-IO checks run first sequentially; `OutsideReading` runs alone so its
  `accepted.txt` integrity check observes no concurrent writer. -/
  parallel : Bool
  action : IO Unit

private def registry : Array Entry := #[
  -- Fast in-memory checks (compiled native code, no Lake subprocesses)
  ⟨"AuditCharge", false, AuditCharge.main⟩,
  ⟨"WrittenCharge", false, WrittenCharge.main⟩,
  ⟨"ProofArguments", false, ProofArguments.main⟩,
  ⟨"GoalClause", false, GoalClause.main⟩,
  ⟨"FreivaldsCharge", false, FreivaldsCharge.main⟩,
  ⟨"GuessCharge", false, GuessCharge.main⟩,
  ⟨"EitherCharge", false, EitherCharge.main⟩,
  ⟨"TwiceCharge", false, TwiceCharge.main⟩,
  ⟨"FixedTableSampling", false, FixedTableSampling.main⟩,
  -- Bare confinement & comparator control suite (asserts `accepted.txt` is unmodified while running)
  ⟨"OutsideReading", false, OutsideReading.main⟩,
  -- Heavy SubjectProject checks ordered longest-first (disjoint temp directories; safe concurrently)
  ⟨"WrittenPublish", true, WrittenPublish.main⟩,
  ⟨"WrittenFees", true, WrittenFees.main⟩,
  ⟨"GoalStatement", true, GoalStatement.main⟩,
  ⟨"WrittenViews", true, WrittenViews.main⟩,
  ⟨"WrittenDecisions", true, WrittenDecisions.main⟩,
  ⟨"ProgramForms", true, ProgramForms.main⟩,
  ⟨"FormProof", true, FormProof.main⟩,
  ⟨"CallContract", true, CallContract.main⟩,
  ⟨"WrittenBoundGuard", true, WrittenBoundGuard.main⟩,
  ⟨"CountCharge", true, CountCharge.main⟩,
  ⟨"WrittenModel", true, WrittenModel.main⟩,
  ⟨"GoalClaim", true, GoalClaim.main⟩
]

private structure Options where
  filters : Array String := #[]
  noComparator : Bool := false
  jobs : Option Nat := none
  listOnly : Bool := false

private def parseArgs : List String → Except String Options
  | args => go args {}
where
  go : List String → Options → Except String Options
    | [], opts => .ok opts
    | "--no-comparator" :: rest, opts => go rest { opts with noComparator := true }
    | "--list" :: rest, opts => go rest { opts with listOnly := true }
    | "--filter" :: pat :: rest, opts => go rest { opts with filters := opts.filters.push pat }
    | "--jobs" :: nStr :: rest, opts =>
      match nStr.toNat? with
      | some n => if n > 0 then go rest { opts with jobs := some n } else .error "expected positive integer for --jobs"
      | none => .error s!"invalid integer for --jobs: {nStr}"
    | flag :: _, _ => .error s!"unknown argument: {flag}"

private def matchesFilters (filters : Array String) (name : String) : Bool :=
  if filters.isEmpty then true
  else
    let lower := name.toLower
    filters.any fun pat => lower.contains pat.toLower

private def resolveJobs (opt : Option Nat) : IO Nat := do
  if let some n := opt then return n
  if let some raw ← IO.getEnv "ZKC_FORMAL_JOBS" then
    if let some n := raw.trimAscii.toString.toNat? then
      if n > 0 then return n
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  return min 6 (max 1 cores)

private def formatSeconds (ms : Nat) : String :=
  s!"{ms / 1000}.{(ms % 1000) / 100}s"

private def runOne (entry : Entry) : IO (String × Nat × Option String) := do
  let start ← IO.monoMsNow
  match ← entry.action.toBaseIO with
  | .ok () => return (entry.name, (← IO.monoMsNow) - start, none)
  | .error err => return (entry.name, (← IO.monoMsNow) - start, some (toString err))

def run (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"{msg}\nusage: zkc-formal-checks [--filter <substr>]... [--no-comparator] [--jobs <n>] [--list]"
      return 2
  if opts.listOnly then
    for entry in registry do
      IO.println entry.name
    return 0
  let selected := registry.filter fun e => matchesFilters opts.filters e.name
  if selected.isEmpty then
    IO.eprintln "zkc-formal-checks: no checks matched the given --filter arguments"
    return 2
  let totalStart ← IO.monoMsNow
  let sequential := selected.filter (!·.parallel)
  let parallel := selected.filter (·.parallel)
  let workers ← resolveJobs opts.jobs
  let paranoid := (← IO.getEnv "ZKC_PARANOID").isSome
  let exitCode ← IO.FS.withTempDir fun shared => do
    setSharedSubjects (some shared)
    try
      let mut results : Array (String × Nat × Option String) := #[]
      for entry in sequential do
        let res ← runOne entry
        results := results.push res
        match res with
        | (name, ms, none) => IO.println s!"[check] {name}: ok ({formatSeconds ms})"
        | (name, ms, some err) => IO.eprintln s!"[check] {name}: FAILED ({formatSeconds ms})\n{err}"
      if !parallel.isEmpty then
        if workers <= 1 || parallel.size == 1 then
          for entry in parallel do
            let res ← runOne entry
            results := results.push res
            match res with
            | (name, ms, none) => IO.println s!"[check] {name}: ok ({formatSeconds ms})"
            | (name, ms, some err) => IO.eprintln s!"[check] {name}: FAILED ({formatSeconds ms})\n{err}"
        else
          let nextIdx ← Std.Mutex.new (0 : Nat)
          let outLock ← Std.Mutex.new ()
          let slotResults ← Std.Mutex.new (Array.replicate parallel.size ("", 0, (none : Option String)))
          let count := min workers parallel.size
          let cores := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
          let perWorker := max 2 (cores / count)
          ZkcFormalTests.SubjectProject.setLakeJobs (some perWorker)
          try
            let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty count
            for _ in [:count] do
              let task ← IO.asTask (prio := .dedicated) do
                while true do
                  let idx? ← nextIdx.atomically do
                    let i ← get
                    if i < parallel.size then
                      set (i + 1)
                      pure (some i)
                    else
                      pure none
                  let some idx := idx? | break
                  if h : idx < parallel.size then
                    let res ← runOne parallel[idx]
                    slotResults.atomically do modify (·.set! idx res)
                    outLock.atomically do
                      match res with
                      | (name, ms, none) => IO.println s!"[check] {name}: ok ({formatSeconds ms})"
                      | (name, ms, some err) => IO.eprintln s!"[check] {name}: FAILED ({formatSeconds ms})\n{err}"
              tasks := tasks.push task
            for task in tasks do
              IO.ofExcept (← IO.wait task)
          finally
            ZkcFormalTests.SubjectProject.setLakeJobs none
          let parRes ← slotResults.atomically get
          results := results ++ parRes
      let failures := results.filter (·.2.2.isSome)
      if !failures.isEmpty then
        IO.eprintln s!"zkc-formal-checks: {failures.size} of {results.size} checks failed"
        return (1 : UInt32)
      let (pairs, _) ← accepted shared
      if !opts.noComparator && !pairs.isEmpty then
        let jStart ← IO.monoMsNow
        Judgment.run shared paranoid
        IO.println s!"[check] Judgment ({pairs.length} pairs): ok ({formatSeconds ((← IO.monoMsNow) - jStart)})"
      else if opts.noComparator && !pairs.isEmpty then
        IO.println s!"[check] Judgment skipped (--no-comparator; {pairs.length} accepted pairs collected)"
      IO.println s!"zkc-formal-checks: {results.size} checks passed in {formatSeconds ((← IO.monoMsNow) - totalStart)}"
      return (0 : UInt32)
    finally
      setSharedSubjects none
  return exitCode

end ZkcFormalTools.Checks.Main

def main (args : List String) : IO UInt32 :=
  ZkcFormalTools.Checks.Main.run args
