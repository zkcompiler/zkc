import Zkc.Tools.Audit

namespace ZkcFormalTools

open Zkc.Tools.Audit

/-- Pinned upstream proofs participate in transitive axiom checking. Project modules
and their logical declarations are replayed locally. -/
def policy : Policy where
  axioms := allowedAxioms.push ``Classical.choice
  packages := #[`Mathlib, `VCVio, `PolyFun]
  parts := compilerParts ++
    #[(`ZkcFormal, .library), (`ZkcFormalTests, .tests), (`ZkcFormalTools, .tools)]

/-- Strict 2-axiom policy for the interactive formal libraries (`propext` and `Quot.sound` only,
with no trusted third-party packages such as Mathlib, VCVio, or PolyFun). -/
def interactivePolicy : Policy where
  axioms := allowedAxioms
  packages := #[]
  parts := policy.parts

/-- The modules of the judgment by fees. -/
def feeModules : Array Lean.Name := #[`ZkcFormal.ChargedJudgment, `ZkcFormal.ChargedProbability,
  `ZkcFormal.ChargedReturn, `ZkcFormal.Written.Contract, `ZkcFormal.Written.Fees,
  `ZkcFormal.Written.FeeRules]

/-- What the formal library keeps apart. The value of a process and its reading are what a
statement of soundness means and what every method of proof reads: they import nothing of the
judgment by fees. What a contract of a call says is a statement that a library's protocol
publishes: it imports neither the rules for the generator of proofs, nor the reading of a
process as a computation, nor a theorem from the judgment to a probability. -/
def formalApart : Array Apart := #[
  { above := #[`ZkcFormal.Value, `ZkcFormal.Written.Value, `ZkcFormal.Reading], below := feeModules
    because := "the value of a process and its reading do not read the judgment by fees" },
  { above := #[`ZkcFormal.Written.Contract]
    below := #[`ZkcFormal.Written.FeeRules, `ZkcFormal.Reading, `ZkcFormal.ChargedReturn,
      `ZkcFormal.Value]
    because := "what a contract of a call says reads no rule of a generator, no reading of a program and no theorem to a probability" }]

/-- The dependencies available to the formal semantics, for ordinary and meta imports. Of the
compiler package beside the core, the vocabulary and the subject library: the commands that ask
the kernel to compute (`Zkc.Kernel`), by which the producer of forms takes the normal form of a
program's data. The frontend is not among them. -/
def formalLibrary (directory : System.FilePath) : Library :=
  { name := "formal", root := `ZkcFormal, imports := some #[`Init, `Std, `Lean, `Zkc.Core,
      `Zkc.Vocabulary, `Zkc.Subject, `Zkc.Kernel, `Mathlib, `VCVio, `PolyFun], directory,
    apart := formalApart }

/-- Source-facing clients recheck admission and refer to elaboration. Each client is
a separate replay root outside the formal semantics library. -/
def publicIssuers (directory : System.FilePath) : Array Library :=
  #[`ZkcFormalTools.DrawCharge].map fun root =>
    { name := toString root, root, kind := .tests, directory }

/-- The 3-axiom formal package libraries (public formal library, formal tests, and public issuers). -/
def formalLibraries (directory : System.FilePath) : Array Library := #[
  formalLibrary directory,
  { name := "tests of the formal library", root := `ZkcFormalTests, kind := .tests, directory }] ++
  publicIssuers directory

/-- Exact non-Mathlib import allowlists for the 2-axiom interactive libraries. -/
def processJudgmentImports : Array Lean.Name := #[`Init, `Zkc.Core]
def worldObservationImports : Array Lean.Name := #[`Init, `Zkc.Core, `ZkcFormal.ProcessJudgment]
def interactiveImports : Array Lean.Name :=
  #[`Init, `Zkc.Core, `ZkcFormal.ProcessJudgment, `ZkcFormal.WorldObservation]

/-- The 2-axiom interactive formal libraries and their mathematical test controls. -/
def interactiveLibraries (directory : System.FilePath) : Array Library := #[
  { name := "interactive security", root := `ZkcFormal.Interactive,
    imports := some interactiveImports, directory },
  { name := "process judgments", root := `ZkcFormal.ProcessJudgment,
    imports := some processJudgmentImports, directory },
  { name := "world observations", root := `ZkcFormal.WorldObservation,
    imports := some worldObservationImports, directory },
  { name := "interactive mathematical controls", kind := .tests,
    root := `ZkcFormalTests.Interactive, directory },
  { name := "world observation controls", kind := .tests,
    root := `ZkcFormalTests.WorldObservation, directory }]

/-- Verify the configuration actually handed to the package audit. Source clients
are required even when the local build cache contains all of their dependencies. -/
def checkIssuers (configured : Array Library) : IO Unit := do
  for root in [`ZkcFormalTools.DrawCharge] do
    unless configured.any (fun lib => lib.root == root && lib.withoutReplay.isNone) do
      throw (IO.userError s!"missing public kernel replay root {root}")

/-- Exercise the formal library's import policy on a module with a frontend meta import. -/
def frontendImportControl (directory : System.FilePath) : Control :=
  let root := `ZkcFormalTools.Controls.FrontendImport
  { description := "a frontend meta import in the formal library"
    library := { formalLibrary directory with root, directory := none, withoutReplay := anotherRule }
    rule := .importOutside
    isRefusal := fun finding => finding.subject == root }

/-- Exercise the rule that keeps the value apart from the judgment by fees, on a module that is
listed with the value and imports the judgment. -/
def valueReadsFeesControl : Control :=
  let root := `ZkcFormalTools.Controls.ValueReadsFees
  { description := "a module of the value that imports the judgment by fees"
    library := { name := "kept apart", root, withoutReplay := anotherRule
                 apart := #[{ above := #[root], below := feeModules
                              because := "the value of a process does not read the judgment by fees" }] }
    rule := .layers
    isRefusal := fun finding => finding.subject == root &&
      (finding.line.splitOn "ZkcFormal.ChargedJudgment").length > 1 }

/-- Negative controls specific to the 3-axiom formal library policy. -/
def formalControls (directory : System.FilePath) : Array Control :=
  #[frontendImportControl directory, valueReadsFeesControl]

/-- Exercise the 2-axiom interactive policy on a theorem using `Classical.choice`. -/
def classicalChoiceControl : Control :=
  let root := `ZkcFormalTools.Controls.ClassicalChoice
  { description := "a theorem using `Classical.choice` under the interactive 2-axiom policy"
    library := { name := "interactive classical choice", root,
                 imports := some interactiveImports, withoutReplay := anotherRule }
    rule := .axiom_
    isRefusal := fun finding =>
      finding.subject == `ZkcFormalTools.Controls.usesChoice &&
      (finding.line.splitOn "Classical.choice").length > 1 }

/-- Exercise the interactive import allowlist on a Mathlib import. -/
def mathlibImportControl : Control :=
  let root := `ZkcFormalTools.Controls.MathlibImport
  { description := "a Mathlib import under the interactive import allowlist"
    library := { name := "interactive mathlib import", root,
                 imports := some interactiveImports, withoutReplay := anotherRule }
    rule := .importOutside
    isRefusal := fun finding =>
      finding.subject == root &&
      (finding.line.splitOn "Mathlib.Tactic.Linter.DirectoryDependency").length > 1 }

/-- Exercise the interactive import allowlist on a `ZkcFormal.Written.*` import. -/
def formalOutsideImportControl : Control :=
  let root := `ZkcFormalTools.Controls.FormalOutsideImport
  { description := "a `ZkcFormal.Written` import under the interactive import allowlist"
    library := { name := "interactive formal outside import", root,
                 imports := some interactiveImports, withoutReplay := anotherRule }
    rule := .importOutside
    isRefusal := fun finding =>
      finding.subject == root &&
      (finding.line.splitOn "ZkcFormal.Written.FiniteModel").length > 1 }

/-- Negative controls specific to the 2-axiom interactive library policy. -/
def interactiveControls : Array Control :=
  #[classicalChoiceControl, mathlibImportControl, formalOutsideImportControl]

/-- Full 3-axiom formal audit profile (includes shared compiler controls + formal controls). -/
def formalProfile (directory : System.FilePath) : Profile where
  name := "formal"
  libraries := formalLibraries
  policy := policy
  additionalControls := formalControls directory
  includeSharedControls := true

/-- Strict 2-axiom interactive audit profile (runs interactive-specific controls under
`interactivePolicy`, avoiding duplicate execution of shared compiler controls when paired with
`formalProfile`). -/
def interactiveProfile (includeSharedControls : Bool := false) : Profile where
  name := "interactive"
  libraries := interactiveLibraries
  policy := interactivePolicy
  additionalControls := interactiveControls
  includeSharedControls := includeSharedControls

end ZkcFormalTools
