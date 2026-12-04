import ZkcFormalTools.Policy

open Lean Zkc.Tools.Audit

/-- Run inside the generated Lake package so both baselines, generated checks, and all their
project imports are audited from their private artifacts via `Audit.audit` (kernel replay,
`@[extern]`, `@[implemented_by]`, `_unsafe_rec`, import rules, and the allowed axioms, followed through every dependency). -/
def checkCertificates : IO Unit := do
  initSearchPath (← findSysroot)
  let baseCache ← IO.mkRef ({} : Std.HashMap (Array Name) Environment)
  let roots := #[`Baseline, `SameLog]
  -- Probe: a prebuilt upstream package (`AuditVendor`) importing a project module (`Baseline`)
  -- and introducing a private axiom must be refused by BOTH `.kernel` and `.axiom_` rules.
  let probe ← importModules #[{module := `AuditLocal}] {} (loadExts := false) (level := .private)
  let probeReport ← audit probe
    #[{name := "local replay fixture", root := `AuditLocal},
      {name := "source certificate", root := `Baseline}]
    { ZkcFormalTools.policy with packages := #[`AuditVendor] } (some baseCache)
  unless probeReport.findings.any (fun f => f.rule == .kernel &&
      f.line.startsWith "a prebuilt library imports project module ") do
    throw (IO.userError "a prebuilt library could preload a project proof into kernel replay")
  unless probeReport.findings.any (fun f => f.rule == .axiom_ &&
      f.subject == `AuditLocal.fromExternal) do
    throw (IO.userError "axiom traversal missed a private upstream dependency")
  -- Audit all generated certificate and check modules through `Audit.audit`.
  let env ← importModules #[{module := `Checks}, {module := `OddFork}] {} (loadExts := false)
    (level := .private)
  let libraries := #[`Baseline, `SameLog, `Checks, `OddFork].map fun root =>
    ({name := root.toString, root} : Library)
  let report ← audit env libraries ZkcFormalTools.policy (some baseCache)
  for line in report.lines do IO.println line
  for finding in report.findings do IO.println finding.line
  unless report.findings.isEmpty do
    throw (IO.userError s!"written certificate audit reported {report.findings.size} finding(s)")
  let issuances := roots.flatMap fun root =>
    #[`certified_source_admitted, `certified_core_admitted, `admitted_exists, `RelationAdmitted, `ExtractorAdmitted].map (root ++ ·)
  let theorems := issuances ++ #[`Named.certified_source_admitted, `Context.certified_source_admitted,
    `Reordered.certified_core_admitted, `RolesReversed.certified_source_admitted,
    `ScalarGuard.certified_core_admitted,
    `WrittenControls.missing_compiled_guard, `WrittenControls.compiled_wrong_extractor,
    `WrittenControls.compiled_wrong_relation, `WrittenControls.missing_guard_admitted,
    `WrittenControls.permitted_counterexample, `WrittenControls.wrong_extractor,
    `WrittenControls.wrong_relation, `WrittenControls.wrong_verifier,
    `OddFork.schnorr_returns, `OddFork.sameLog_returns, `OddFork.compiled_witnesses,
    `OddFork.reversed_numerator, `OddFork.zero_refinement]
  for name in theorems do
    unless (env.find? name).any (· matches .thmInfo _) do
      throw (IO.userError s!"missing theorem {name}")
  IO.println s!"{theorems.size} written theorems, axioms {report.axioms}"

#eval checkCertificates
