import Std.Sync.Mutex

set_option autoImplicit false

/-!
# Shared test and check runner utilities

Provides a single CLI option parser, job-count resolver (`--jobs` > driver env > `ZKC_JOBS` >
hardware cap), JSON escaping, timing formatter, and bounded dedicated-thread worker pool shared
across compiler and formal test drivers (`zkc-frontend-tests`, `zkc-printed-packages`,
`zkc-formal-checks`, `zkc-interactive-checks`, and `zkc-core-tests`).

Intentionally imports only `Std.Sync.Mutex` (no `Lean`, `Lake`, or `Zkc.*` imports) so every
driver binary stays lightweight and free of audit-boundary entanglements.
-/

namespace Zkc.Tools.TestRunner

/-- Standard CLI flags shared across test and check drivers. -/
structure CliOptions where
  filters : Array String := #[]
  listOnly : Bool := false
  jobs : Option Nat := none
  timing : Bool := false
  json : Bool := false
  deriving Inhabited

/-- Opt-in mask controlling which standard CLI flags a driver accepts. -/
structure CliConfig where
  allowFilter : Bool := true
  allowList : Bool := true
  allowJobs : Bool := true
  allowTiming : Bool := false
  allowJson : Bool := false

/-- Parse standard CLI flags with an optional driver-specific flag hook `parseExtra`.
Rejects missing argument values, flag-like values after `--filter`/`--jobs`, empty filter
patterns, and non-positive `--jobs` counts. -/
def parseArgsWith {Extra : Type} (config : CliConfig) (initial : Extra)
    (parseExtra : Extra → List String → Option (Except String (Extra × List String)))
    (args : List String) : Except String (CliOptions × Extra) :=
  go args {} initial
where
  go (current : List String) (opts : CliOptions) (extra : Extra) :
      Except String (CliOptions × Extra) :=
    match current with
    | [] => .ok (opts, extra)
    | flag :: rest =>
      if config.allowList && flag == "--list" then
        go rest { opts with listOnly := true } extra
      else if config.allowTiming && flag == "--timing" then
        go rest { opts with timing := true } extra
      else if config.allowJson && flag == "--json" then
        go rest { opts with json := true } extra
      else if config.allowFilter && flag == "--filter" then
        match rest with
        | [] => .error "expected a pattern after --filter"
        | pat :: tail =>
          if pat.isEmpty || pat.startsWith "--" then
            .error s!"expected a pattern after --filter, got '{pat}'"
          else
            go tail { opts with filters := opts.filters.push pat } extra
      else if config.allowJobs && flag == "--jobs" then
        match rest with
        | [] => .error "expected a positive integer after --jobs"
        | nStr :: tail =>
          if nStr.startsWith "--" then
            .error s!"expected a positive integer after --jobs, got '{nStr}'"
          else
            match nStr.toNat? with
            | some n =>
              if n > 0 then
                go tail { opts with jobs := some n } extra
              else
                .error "expected positive integer for --jobs"
            | none => .error s!"invalid integer for --jobs: {nStr}"
      else
        match parseExtra extra (flag :: rest) with
        | some (.ok (extra', rest')) =>
          if _h : rest'.length < (flag :: rest).length then
            go rest' opts extra'
          else
            .error s!"internal error: option handler for {flag} did not consume input"
        | some (.error msg) => .error msg
        | none => .error s!"unknown argument: {flag}"
  termination_by current.length

/-- Parse standard CLI flags without driver-specific extensions. -/
def parseArgs (config : CliConfig) (args : List String) : Except String CliOptions :=
  (parseArgsWith config () (fun _ _ => none) args).map Prod.fst

/-- Case-insensitive substring match against configured filters (empty filters match all). -/
def matchesFilters (filters : Array String) (name : String) : Bool :=
  if filters.isEmpty then true
  else
    let lower := name.toLower
    filters.any fun pat => lower.contains pat.toLower

/-- Filter an array of named items using `matchesFilters`. -/
def filterByName {α : Type} (filters : Array String) (nameOf : α → String)
    (items : Array α) : Array α :=
  items.filter fun item => matchesFilters filters (nameOf item)

/-- Minimal RFC 8259 JSON string escaping without importing `Lean`. -/
def jsonEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      if c.toNat < 0x20 then
        let hi := c.toNat / 16
        let lo := c.toNat % 16
        let hex (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
        out := out ++ s!"\\u00{hex hi}{hex lo}"
      else
        out := out.push c
  return out ++ "\""

/-- Format milliseconds as `S.Ts` (tenths of a second). -/
def formatSeconds (ms : Nat) : String :=
  s!"{ms / 1000}.{(ms % 1000) / 100}s"

/-- Print a list of selected suite/check names in plain text or `{"suites": [...]}` JSON. -/
def printList (names : Array String) (json : Bool := false) : IO Unit := do
  if json then
    let escaped := names.toList.map jsonEscape
    IO.println s!"\{\"suites\": [{", ".intercalate escaped}]}"
  else
    for name in names do
      IO.println name

/-- Hardware concurrency count, floored at 1. -/
def hardwareCores : IO Nat :=
  return max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat

private def parsePositiveEnv (varName : String) : IO (Option Nat) := do
  if let some raw ← IO.getEnv varName then
    if let some n := raw.trimAscii.toString.toNat? then
      if n > 0 then return some n
  return none

/-- Resolve worker count with precedence:
explicit `--jobs` > driver-specific env var > global `ZKC_JOBS` > `min defaultCap cores`. -/
def resolveJobs (cliJobs? : Option Nat) (envVar? : Option String := none)
    (defaultCap : Nat := 8) : IO Nat := do
  if let some n := cliJobs? then
    return max 1 n
  if let some envVar := envVar? then
    if let some n ← parsePositiveEnv envVar then
      return n
  if let some n ← parsePositiveEnv "ZKC_JOBS" then
    return n
  return min (max 1 defaultCap) (← hardwareCores)

/-- Outcome of a timed sequential or parallel check action. -/
structure TimedResult where
  name : String
  durationMs : Nat
  error? : Option String := none
  deriving Inhabited

/-- Run `action` under `.toBaseIO`, recording wall time and capturing any `IO.Error`. -/
def runTimed (name : String) (action : IO Unit) : IO TimedResult := do
  let start ← IO.monoMsNow
  match ← action.toBaseIO with
  | .ok () => return { name, durationMs := (← IO.monoMsNow) - start, error? := none }
  | .error err => return { name, durationMs := (← IO.monoMsNow) - start, error? := some (toString err) }

/-- Run `work` over every item using a bounded pool of `min (max 1 jobs) items.size` dedicated
OS threads. Every item and every `onComplete` callback runs under `.toBaseIO`, `onComplete` is
serialized under a dedicated mutex, every spawned task is always joined before returning, and
results are returned in original input order. -/
def runPool {α β : Type} (jobs : Nat) (items : Array α) (work : α → IO β)
    (onComplete : Nat → Except IO.Error β → IO Unit := fun _ _ => pure ()) :
    IO (Array (Except IO.Error β)) := do
  if items.isEmpty then return #[]
  let workers := min (max 1 jobs) items.size
  if workers <= 1 then
    let mut results : Array (Except IO.Error β) := Array.mkEmpty items.size
    for h : i in [:items.size] do
      let res ← (work items[i]).toBaseIO
      discard <| (onComplete i res).toBaseIO
      results := results.push res
    return results
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let outLock ← Std.Mutex.new ()
  let slots ← Std.Mutex.new (Array.replicate items.size (none : Option (Except IO.Error β)))
  let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty workers
  for _ in [:workers] do
    let task ← IO.asTask (prio := .dedicated) do
      while true do
        let idx? ← nextIdx.atomically do
          let i ← get
          if i < items.size then
            set (i + 1)
            pure (some i)
          else
            pure none
        let some idx := idx? | break
        if h : idx < items.size then
          let res ← (work items[idx]).toBaseIO
          slots.atomically do
            modify fun arr => arr.set! idx (some res)
          outLock.atomically do
            discard <| (onComplete idx res).toBaseIO
    tasks := tasks.push task
  -- Always join every spawned thread before reading results.
  for task in tasks do
    discard <| IO.wait task
  let raw ← slots.atomically get
  return raw.map fun
    | some res => res
    | none => .error (IO.userError "internal error: missing worker pool result")

/-- Run `runPool` and, after every worker thread has joined, either return all values in order
or throw the first `IO.Error`. -/
def runPoolOrThrow {α β : Type} (jobs : Nat) (items : Array α) (work : α → IO β)
    (onComplete : Nat → Except IO.Error β → IO Unit := fun _ _ => pure ()) :
    IO (Array β) := do
  let raw ← runPool jobs items work onComplete
  let mut out : Array β := Array.mkEmpty raw.size
  for res in raw do
    match res with
    | .ok val => out := out.push val
    | .error err => throw err
  return out

end Zkc.Tools.TestRunner
