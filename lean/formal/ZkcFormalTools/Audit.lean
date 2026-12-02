import Zkc.Tools.Audit.Coverage
import Zkc.Tools.Audit.Controls
import ZkcFormalTools.Policy
import ZkcFormalTools.DrawCharge
import ZkcFormalTools.Controls.FrontendImport
import ZkcFormalTools.Controls.ValueReadsFees
import ZkcFormalTools.Controls.ClassicalChoice
import ZkcFormalTools.Controls.MathlibImport
import ZkcFormalTools.Controls.FormalOutsideImport

/-! `zkc-formal-audit`: library coverage and unified kernel/policy audit of the formal package
(both the 3-axiom formal profile and the strict 2-axiom interactive profile). -/

open Zkc.Tools.Audit ZkcFormalTools

private inductive FormalAuditMode where
  | full
  | issuersOnly
  | interactiveOnly

private def runIssuersOnly (directory : System.FilePath) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let libs := publicIssuers directory
  checkIssuers libs
  let mut modules : Array Lean.Import := #[]
  for lib in libs do
    for module in ← modulesToLoad lib do
      modules := modules.push { module }
  let env ← Lean.importModules modules {} (loadExts := false) (level := .private)
  let report ← audit env libs ZkcFormalTools.policy
  for finding in report.findings do IO.println finding.line
  for line in report.lines do IO.println line
  IO.println s!"{report.declarations} declarations, which reach {report.reached} constants and the axioms {", ".intercalate (report.axioms.toList.map toString)}"
  IO.println s!"audit (issuers): {report.findings.size} findings in {libs.size} libraries"
  return if report.findings.isEmpty then 0 else 1

/-- Run the formal package audit.
- Default (no args): formal library coverage check, 3-axiom formal profile, and strict 2-axiom
  interactive profile with all shared and package-specific negative controls.
- `--issuers-only`: replay and audit public source issuers (`DrawCharge`) without re-running
  all unrelated package profiles.
- `--interactive-only`: replay and audit the 2-axiom interactive libraries and all controls. -/
def main (args : List String) : IO UInt32 := do
  let mode ← match args with
    | [] => pure FormalAuditMode.full
    | ["--issuers-only"] => pure FormalAuditMode.issuersOnly
    | ["--interactive-only"] => pure FormalAuditMode.interactiveOnly
    | _ =>
      IO.eprintln "usage: zkc-formal-audit [--issuers-only | --interactive-only]"
      return 2
  let directory ← packageDirectory
  match mode with
  | .full =>
    unless ← checkLibraryCoverage directory #[`ZkcFormal, `ZkcFormalTests, `ZkcFormalTools] "formal" do
      return 1
    checkIssuers (formalLibraries directory)
    runProfiles #[formalProfile directory, interactiveProfile false] (fun d => d / ".." / "compiler")
  | .issuersOnly =>
    runIssuersOnly directory
  | .interactiveOnly =>
    runProfiles #[interactiveProfile true] (fun d => d / ".." / "compiler")
