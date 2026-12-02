import Zkc.Tools.Audit
import Zkc.Tools.Audit.Coverage
import Zkc.Tools.Audit.Controls

/-! `zkc-audit`: the audit of the core, vocabulary, subject library, and core and vocabulary tests (`Zkc.Tools.Audit`). -/

open Zkc.Tools.Audit

/-- The shipped libraries of the package (without the test suites). -/
def coreLibraries (directory : System.FilePath) : Array Library := #[
  { name := "core", root := `Zkc.Core, imports := some coreImports, directory,
    generic := coreGeneric, concrete := coreConcrete },
  { name := "vocabulary", root := `Zkc.Vocabulary, imports := some vocabularyImports, directory },
  { name := "subject", root := `Zkc.Subject, imports := some (vocabularyImports.push `Zkc.Vocabulary), directory }]

/-- All audited libraries of the package, with optional skip reason for test kernel replay. -/
def libraries (testWithoutReplay : Option String := none) (directory : System.FilePath) :
    Array Library :=
  coreLibraries directory ++ #[
    { name := "tests of the core", root := `Zkc.Tests.Core, kind := .tests, directory,
      withoutReplay := testWithoutReplay },
    { name := "tests of the vocabulary", root := `Zkc.Tests.Vocabulary, kind := .tests,
      directory, withoutReplay := testWithoutReplay }]

private inductive AuditMode where
  | full
  | libsOnly
  | noTestReplay

def main (args : List String) : IO UInt32 := do
  let mode ← match args with
    | [] => pure AuditMode.full
    | ["--libs-only"] => pure AuditMode.libsOnly
    | ["--no-test-replay"] => pure AuditMode.noTestReplay
    | _ =>
      IO.eprintln "usage: zkc-audit [--libs-only | --no-test-replay]"
      return 2
  unless ← checkLibraryCoverage (← packageDirectory) #[`Zkc] "compiler" do return 1
  match mode with
  | .full => run (libraries none)
  | .libsOnly => run coreLibraries
  | .noTestReplay =>
    run (libraries (some "skipped by --no-test-replay (run `just audit` for full test replay)"))
