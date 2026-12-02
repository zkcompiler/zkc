import Zkc.Tools.Audit
import ZkcFormalTools.Policy
import ZkcFormal.WorldObservation
import ZkcFormal.Written.FiniteModel
import Zkc.Core.Evidence.ProtocolReadback
import Zkc.Frontend.Written.Root
import Zkc.Frontend.Syntax.Parser
import ZkcFormalTests.Reuse.Controls
import ZkcFormalTests.SourceHonestSumcheck

/-!
# Unified interactive check driver (`zkc-interactive-checks`)

Runs the source protocol certificate checks (sharing a per-process `AdmitCache` across
`SourceProtocolRoots`, `Reuse`, and `SourceHonestSumcheck`), the world-observation private
projection control, and the 2-axiom kernel replay audit of the interactive formal libraries in
one compiled native executable.

Usage: `lake exe zkc-interactive-checks [--filter <substr>]... [--list]`
-/

namespace ZkcFormalTools.InteractiveChecks

open Zkc.Core Zkc.Frontend ZkcFormal.World ZkcFormal.Written ZkcFormalTests

private def runSourceProtocols : IO Unit := do
  let root := (← IO.currentDir) / ".." / ".."
  let cache : SourceProtocolRoots.AdmitCache ← IO.mkRef {}
  SourceProtocolRoots.checkAll root (cache? := some cache)
  Reuse.run root 0 (cache? := some cache)
  let cases : List (Nat × SourcePairReadback.Variant × Option (String × String) × String) := [
    (0, .original, none, "empty reduction and terminal guard"),
    (1, .original, none, "one message and restriction"),
    (10, .original, none, "approved Pairs"),
    (10, .affine, none, "affine evaluation"),
    (10, .original, some ("(sum(table[0..2^v]), sum(table[2^v..2^(v + 1)]))",
      "(sum(table[2^v..2^(v + 1)]), sum(table[0..2^v]))"), "swapped honest endpoints"),
    (10, .original, some ("def bind(state, r): fix_first(state, r)",
      "def bind(state, r): fix_first(state, r + r)"), "wrong private restriction"),
    (10, .original, some ("guard @V reduced.value == evaluate(values, reduced.point)",
      "guard @V claim == evaluate(values, reduced.point)"), "stale terminal claim")]
  for (n, variant, edit, label) in cases do
    let cacheKey? : Option String :=
      match n, variant, edit with
      | 0, .original, none => some "sumcheck:rounds=0"
      | 1, .original, none => some "sumcheck:rounds=1"
      | 10, .original, none => some "sumcheck:original"
      | 10, .affine, none => some "sumcheck:affine"
      | _, _, _ => none
    let build : IO (SourceInput × (Array String → IO (Option SourceInput))) := do
      let path := root / "examples/sumcheck_example.zkc"
      let entry ← if n == 10 then SourcePairReadback.source .original path
        else SourceProtocolRoots.replaceOnce path "Proof = Sumcheck<10>" s!"Proof = Sumcheck<{n}>"
      let load (parts : Array String) : IO (Option SourceInput) := do
        if let some (before, after) := edit then
          if parts.back? == some "sumcheck" then
            return some (← SourceProtocolRoots.replaceOnce (root / "examples/sumcheck.zkc") before after)
        SourcePairReadback.loadModule root variant parts
      return (entry, load)
    let c ← match cacheKey? with
      | some key => SourceProtocolRoots.admitRootCached (some cache) key build
      | none =>
        let (entry, load) ← build
        SourceProtocolRoots.admitRoot entry load
    let e := c.emission
    let key : Key := ⟨c.id⟩
    let found := (SourceHonestSumcheck.atSource c n variant).isSome
    unless found == edit.isNone do throw (IO.userError s!"{label}: joint certificate={found}")
    if label ∈ ["swapped honest endpoints", "wrong private restriction"] then
      unless SourceHonestSumcheck.openVerifier e c.evidence key n == some true do
        throw (IO.userError s!"{label}: expected open verifier certificate")
    IO.println s!"{label}: rounds={n}, admitted definitions={e.named.definitions.length}, certificate={found}"

  let entry ← SourcePairReadback.source .original (root / "examples/sumcheck_example.zkc")
  let changed ← SourceProtocolRoots.admitRoot entry fun parts => do
    if parts.back? == some "polynomial" then
      return some (← SourceProtocolRoots.replaceOnce (root / "libraries/zkc/polynomial.zkc")
        "external(\"Zkc.Polynomial.extension\")" "external(\"Example.otherExtension\")")
    SourcePairReadback.loadModule root .original parts
  unless (SourceHonestSumcheck.certificate changed.emission changed.evidence ⟨changed.id⟩ 10 .original).isSome &&
      (SourceHonestSumcheck.atSource changed 10 .original).isNone do
    throw (IO.userError "expected joint completeness with a different source binding")
  IO.println "Alternative extension binding: joint completeness retained, source association refused"

private def checkPrivateProjection (a : Admitted Standard) (root : Key) : Except String Unit := do
  let p := a.program
  let some ⟨shape, member⟩ := ProtocolEntry.locatePorts p.headers root 2 [] []
    | throw "missing two-role root"
  let M := FiniteModel.model
  let net := (Statements.projections p M member [] .nil).1
  let .call (.own kind [] at_ _ _ τ) _ := net 1 | throw "remapped owner must request the private coin"
  unless at_.site.through.length == 1 do throw "private coin must belong to the child application"
  let [⟨site, .given _ 1 [], _⟩] := shape.events [] id | throw "unexpected declared listeners"
  unless site == at_.site do throw "projected owner has a different site"
  -- Every honest continuation is authorized, independently of any candidate replacement.
  have _ := projections_scoped net
  have _ := @admitted_replacement_reads _ M (fun _ _ => none) a _ member [] .nil 1 (net 1)
    (projections_scoped net 1)
  match quiet : net 0 with
  | .done _ =>
    have denied : ¬ (Access.ofProjections net).hears 0 kind 1 at_ τ := by
      change ¬ Offers (net 0) _
      rw [quiet]
      exact id
    let impostor : Zkc.Core.Program M (HList (RV M 0) []) :=
      .call (.hear kind 1 at_ τ) (fun _ => .done .nil)
    have _ : ¬ Scoped (Access.ofProjections net) 0 impostor :=
      fun authorized => denied authorized.1
    return ()
  | _ => throw "the other role must finish without a source read"

private def runWorldObservation : IO Unit := do
  let text := "\n".intercalate ["module access", "protocol Child roles(A, B)():",
    "    coin @A <- sample bool", "protocol Outer roles(P, V)():",
    "    Child() @(A = V, B = P)", "scheme Private = Outer:", "    prover P",
    "    construction interactive", ""]
  let input : SourceInput := ⟨"access.zkc", Syntax.parseString "access.zkc" text⟩
  let state ← IO.ofExcept (Written.sourceState (← assemble #[input] fun _ => pure none))
  let some selected := state.results.schemes.find? (·.name == "Private")
    | throw (IO.userError "missing scheme")
  let root ← IO.ofExcept (Written.admitInstance state selected.protocol default)
  let run {b : Zkc.Vocabulary.Project.Bindings} (a : Admitted b.vocabulary) : Except String Unit := do
    match b, a with
    | ⟨[], _⟩, program => checkPrivateProjection program ⟨root.id⟩
    | _, _ => throw "unexpected external primitives"
  IO.ofExcept (run root.evidence.admitted)

/-- Explicit 2-axiom policy for the interactive formal libraries (`propext` and `Quot.sound` only,
with no trusted third-party packages like Mathlib or VCVio). -/
private def interactivePolicy : Zkc.Tools.Audit.Policy where
  axioms := Zkc.Tools.Audit.allowedAxioms
  packages := #[]
  parts := ZkcFormalTools.policy.parts

private def runAuditInteractive : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let libraries : Array Zkc.Tools.Audit.Library := #[
    { name := "interactive security", root := `ZkcFormal.Interactive, directory := some ".",
      imports := some #[`Zkc.Core, `ZkcFormal, `Init] },
    { name := "process judgments", root := `ZkcFormal.ProcessJudgment, directory := some ".",
      imports := some #[`Zkc.Core, `Init] },
    { name := "world observations", root := `ZkcFormal.WorldObservation, directory := some ".",
      imports := some #[`Zkc.Core, `ZkcFormal, `Init] },
    { name := "interactive mathematical controls", kind := .tests,
      root := `ZkcFormalTests.Interactive, directory := some "." },
    { name := "world observation controls", kind := .tests,
      root := `ZkcFormalTests.WorldObservation, directory := some "." }]
  let env ← Lean.importModules (libraries.map fun lib => { module := lib.root }) {}
    (loadExts := false) (level := .private)
  let report ← Zkc.Tools.Audit.audit env libraries interactivePolicy
  for line in report.lines do IO.println line
  for finding in report.findings do IO.println finding.line
  IO.println s!"{report.declarations} declarations, {report.reached} reachable constants, axioms {report.axioms}, {report.findings.size} findings"
  unless report.findings.isEmpty do
    throw (IO.userError s!"interactive audit reported {report.findings.size} finding(s)")

private structure Entry where
  name : String
  action : IO Unit

private def registry : Array Entry := #[
  ⟨"SourceProtocols", runSourceProtocols⟩,
  ⟨"WorldObservation", runWorldObservation⟩,
  ⟨"AuditInteractive", runAuditInteractive⟩
]

private structure Options where
  filters : Array String := #[]
  listOnly : Bool := false

private def parseArgs : List String → Except String Options
  | args => go args {}
where
  go : List String → Options → Except String Options
    | [], opts => .ok opts
    | "--list" :: rest, opts => go rest { opts with listOnly := true }
    | "--filter" :: pat :: rest, opts => go rest { opts with filters := opts.filters.push pat }
    | flag :: _, _ => .error s!"unknown argument: {flag}"

private def matchesFilters (filters : Array String) (name : String) : Bool :=
  if filters.isEmpty then true
  else
    let lower := name.toLower
    filters.any fun pat => lower.contains pat.toLower

private def formatSeconds (ms : Nat) : String :=
  s!"{ms / 1000}.{(ms % 1000) / 100}s"

private def runTimed (entry : Entry) : IO (String × Nat × Option String) := do
  let start ← IO.monoMsNow
  match ← entry.action.toBaseIO with
  | .ok () => return (entry.name, (← IO.monoMsNow) - start, none)
  | .error err => return (entry.name, (← IO.monoMsNow) - start, some (toString err))

def run (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"{msg}\nusage: zkc-interactive-checks [--filter <substr>]... [--list]"
      return 2
  if opts.listOnly then
    for entry in registry do IO.println entry.name
    return 0
  let selected := registry.filter fun e => matchesFilters opts.filters e.name
  if selected.isEmpty then
    IO.eprintln "zkc-interactive-checks: no checks matched the given --filter arguments"
    return 2
  let totalStart ← IO.monoMsNow
  -- Overlap the pure frontend/certificate checks with the kernel replay audit when both run.
  let auditEntries := selected.filter (·.name == "AuditInteractive")
  let nonAuditEntries := selected.filter (·.name != "AuditInteractive")
  let auditTask? ← match auditEntries[0]? with
    | some auditEntry =>
      if !nonAuditEntries.isEmpty then
        pure (some (← IO.asTask (prio := .dedicated) (runTimed auditEntry)))
      else
        pure none
    | none => pure none
  let mut results : Array (String × Nat × Option String) := #[]
  for entry in nonAuditEntries do
    let res ← runTimed entry
    results := results.push res
  if let some task := auditTask? then
    results := results.push (← IO.ofExcept (← IO.wait task))
  else
    for entry in auditEntries do
      let res ← runTimed entry
      results := results.push res
  let mut failed := 0
  for (name, ms, err?) in results do
    match err? with
    | none => IO.println s!"[interactive] {name}: ok ({formatSeconds ms})"
    | some err =>
      failed := failed + 1
      IO.eprintln s!"[interactive] {name}: FAILED ({formatSeconds ms})\n{err}"
  if failed > 0 then
    IO.eprintln s!"zkc-interactive-checks: {failed} of {results.size} checks failed"
    return 1
  IO.println s!"zkc-interactive-checks: {results.size} checks passed in {formatSeconds ((← IO.monoMsNow) - totalStart)}"
  return 0

end ZkcFormalTools.InteractiveChecks

def main (args : List String) : IO UInt32 :=
  ZkcFormalTools.InteractiveChecks.run args
