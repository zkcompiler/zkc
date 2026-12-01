import Std.Sync.Mutex
import Zkc.Frontend.Written.Package
import Zkc.Tests.Frontend.PrintedPackageSupport
import Zkc.Tests.Frontend.PrintedFixtures

/-!
The check of printed packages. Every root of the listed examples that the frontend admits is
printed as a Lean module, and Lean is run on the module. A module passes when the kernel
elaborates every definition of it, its theorems rest on `propext` and `Quot.sound` at most, and
the program by names that Lean read from it is the program that the frontend gave to admission.

A module holds one printed form of a program, so the kernel cannot find a wrong print that still
elaborates. Two things stand for that. The comparison with the frontend's program, by value, in
every module; and a fixture with every constructor of the program by names, printed, read by
Lean and compared with the fixture by value.

Four controls show that the check can fail. A program whose call names no definition does not
elaborate, and the kernel command refuses it. A key changed in a definition by names still
elaborates, and only the comparison with the source refuses it. A module compared with the
program of a different source is refused by that comparison. A module whose association alone
is changed still admits, and only the comparison of the association refuses it.

Run from `lean/compiler` with `lake exe zkc-printed-packages`.
-/

open Zkc.Core Zkc.Frontend Zkc.Tests.Frontend
open Zkc.Tests.Frontend.PrintedPackageSupport

namespace PrintedPackages

/-- An example, the edits of its entry file, and how many of its roots are admitted and how
many are not: a root that stops being admitted, or starts to be, is a change to look at. -/
structure Subject where
  label : String
  file : String
  edits : List (String × String) := []
  admitted : Nat
  refused : Nat

def subjects : List Subject := [
  ⟨"Schnorr", "schnorr_example.zkc", [], 1, 2⟩,
  ⟨"ChaumPedersen", "chaum_pedersen.zkc", [], 1, 0⟩,
  ⟨"Sumcheck", "sumcheck_example.zkc", [("Proof = Sumcheck<10>", "Proof = Sumcheck<2>")], 1, 0⟩,
  ⟨"SumcheckTen", "sumcheck_example.zkc", [], 1, 0⟩,
  ⟨"MixedRounds", "mixed_rounds.zkc", [], 1, 0⟩,
  ⟨"Gkr", "gkr_example.zkc", [], 1, 0⟩,
  ⟨"InnerProduct", "inner_product.zkc", [], 2, 0⟩,
  ⟨"Variants", "variants_example.zkc", [], 1, 1⟩,
  ⟨"Fragments", "fragments.zkc", [], 7, 5⟩]

/-- The association that the packages of this check are printed with: none of a scheme. -/
def noAssociation : Association := ⟨[], [], [], [], []⟩

def edits (pairs : List (String × String)) : String :=
  "[" ++ ", ".intercalate (pairs.map fun (before, after) => s!"({literal before}, {literal after})") ++ "]"

def imports (others : List String) : String :=
  String.join ((Written.packageImports ++ others).map (s!"import {·}\n")) ++ "\nopen Zkc.Core\n"

/-- The module of a printed package with what the check asks of it: the axioms of its theorems,
and the comparison of its program by names with the pre-serialized frontend emission. -/
def checkModule (name text title : String) (expectedPath : System.FilePath) : String :=
  imports ["Zkc.Tests.Frontend.PrintedPackageSupport"] ++ s!"namespace {name}\n" ++ text ++
  "#print axioms readback\n#print axioms admitted_exists\n" ++
  s!"#eval Zkc.Tests.Frontend.PrintedPackageSupport.expectWritten {literal title} " ++
  s!"{literal expectedPath.toString} stored association\nend {name}\n"

/-- The fixture, printed, beside the comparison of what Lean reads with the fixture itself. -/
def fixtureModule : String :=
  let printed := PrintedFixtures.definitions.map (Written.storedDefinition (b := PrintedFixtures.bindings))
  imports ["Zkc.Tests.Frontend.PrintedFixtures"] ++ "namespace Fixture\n" ++
  s!"abbrev V : Zkc.Core.Vocabulary := {Written.vocabularyTerm PrintedFixtures.bindings}\n" ++
  String.join ((printed.zipIdx).map fun (text, i) => s!"def printed{i} : Definition V :=\n  {text}\n") ++
  s!"def printed : List (Definition V) := [{", ".intercalate ((List.range printed.length).map (s!"printed{·}"))}]\n" ++
  s!"def printedAssociation : Association := {Written.associationTerm PrintedFixtures.association}\n" ++
  "open Zkc.Tests.Frontend in\n" ++
  "theorem definitions_read : printed = PrintedFixtures.definitions := by decide +kernel\n" ++
  "open Zkc.Tests.Frontend in\n" ++
  "theorem association_read : printedAssociation = PrintedFixtures.association := by decide +kernel\n" ++
  "end Fixture\n"

/-- The text with the first number that follows `marker` after `start` raised by a thousand. -/
def raiseFirst (text start marker : String) : Option String := do
  let before :: later := text.splitOn start | none
  if later.isEmpty then none
  let first :: second :: rest := (start.intercalate later).splitOn marker | none
  let digits := second.takeWhile Char.isDigit
  let number ← digits.toNat?
  let changed := toString (number + 1000) ++ (second.dropWhile Char.isDigit).toString
  return before ++ start ++ marker.intercalate (first :: changed :: rest)

/-- Render the same source root with two substitutions for its family and with an unresolved
definition key. Only full admission needs the family definition to exist. Returns the two
independent Lean checks to run in parallel. -/
private def prepareFamilyAssociations (work : System.FilePath) (p : SourcePackage) (root : Nat) :
    IO (Array (IO (Option String))) := do
  let header := String.join (Written.subjectPackageImports.map (s!"import {·}\n")) ++
    "\nopen Zkc.Core\nnamespace Families\n"
  let render (argument definition : Nat) :=
    let association : Association := { noAssociation with
      families := [⟨⟨7⟩, [.nat argument], ⟨definition⟩⟩] }
    Written.subjectPackage { p with association }
  -- Write the expected value independently of the association printer.
  let valid (name : String) (argument : Nat) := s!"namespace {name}\n" ++ render argument root ++
    s!"def expected : Association := ⟨[⟨⟨7⟩, [.nat {argument}], ⟨{root}⟩⟩], [], [], [], []⟩\n" ++
    "example : subjectPackage.association = expected := rfl\n" ++
    "#guard association = expected\n#guard (admit stored association).isOk\n" ++
    s!"#print axioms readback\n#print axioms admitted_exists\nend {name}\n"
  let familiesPath := work / "Families.lean"
  IO.FS.writeFile familiesPath (header ++ valid "First" 3 ++ valid "Second" 4 ++
    "example : First.subjectPackage.installed = Second.subjectPackage.installed := rfl\n" ++
    "example : First.subjectPackage.association ≠ Second.subjectPackage.association :=\n" ++
    "  by decide +kernel\n" ++
    "end Families\n")
  let missing := (p.named.definitions.map (·.key.number)).foldl max root + 1
  let missingPath := work / "MissingFamily.lean"
  IO.FS.writeFile missingPath (header ++ render 3 missing ++
    "example : elaborateProgram stored = .ok installed := elaborated.elaborates\n" ++
    "#guard match admit stored association with\n" ++
    s!"  | .error [.association e] => e == refuseWhole ⟨{missing}⟩ .association (.key ⟨{missing}⟩)\n" ++
    "  | _ => false\nend Families\n")
  return #[
    (do
      let (ok, output) ← runLean familiesPath #["-DwarningAsError=true"]
      acceptedOutput "Families" ok output
        ["First.readback", "First.admitted_exists", "Second.readback", "Second.admitted_exists"]
      return none),
    (do
      let (ok, output) ← runLean missingPath #["-DwarningAsError=true"]
      refusedOutput "missing family definition" ok output ["(admit stored association).isOk = true"]
        (only := true)
      return some "soundness package: two family substitutions accepted, missing definition refused")
  ]

private def workerCount : IO Nat := do
  if let some raw ← IO.getEnv "ZKC_PACKAGE_JOBS" then
    if let some n := raw.trimAscii.toString.toNat? then
      if n > 0 then return n
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  return min 6 (max 1 cores)

/-- Run independent verification jobs across a bounded pool of dedicated tasks, returning their
results in original order. -/
private def runParallel (jobs : Array (IO (Option String))) : IO (Array (Option String)) := do
  if jobs.isEmpty then return #[]
  let workers := min (← workerCount) jobs.size
  if workers <= 1 then
    return ← jobs.mapM id
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let results ← Std.Mutex.new (Array.replicate jobs.size (none : Option String))
  let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty workers
  for _ in [:workers] do
    let task ← IO.asTask (prio := .dedicated) do
      while true do
        let idx? ← nextIdx.atomically do
          let i ← get
          if i < jobs.size then
            set (i + 1)
            pure (some i)
          else
            pure none
        let some idx := idx? | break
        let line ← jobs[idx]!
        results.atomically do
          modify (·.set! idx line)
    tasks := tasks.push task
  let mut firstError : Option IO.Error := none
  for task in tasks do
    match ← IO.wait task with
    | .ok () => pure ()
    | .error err =>
      if firstError.isNone then firstError := some err
  if let some err := firstError then throw err
  results.atomically get

def run (project work : System.FilePath) : IO Unit := do
  let mut jobs : Array (IO (Option String)) := #[]
  -- the fixture: every constructor of the program by names, printed and read back
  let fixturePath := work / "Fixture.lean"
  IO.FS.writeFile fixturePath (fixtureModule ++
    "#print axioms Fixture.definitions_read\n#print axioms Fixture.association_read\n")
  jobs := jobs.push do
    expectAccepted "Fixture" fixturePath ["definitions_read", "association_read"]
    return some s!"fixture: {PrintedFixtures.definitions.length} definitions and the association read back"
  let mut printed := 0
  let mut control : Option (String × String × Subject × Nat × System.FilePath) := none
  for subject in subjects do
    let state ← compile project subject.file subject.edits
    let mut admitted := 0
    let mut refused := 0
    for root in state.roots.toList.eraseDups do
      match Written.admitInstance state root default with
      | .error _ => refused := refused + 1
      | .ok found =>
        admitted := admitted + 1
        let package := found.emission.package noAssociation
        let text := Written.package package
        let name := s!"{subject.label}{root}"
        let path := work / s!"{name}.lean"
        let expectedPath := work / s!"{name}.expected.json"
        let title := s!"{subject.file}, root {root}"
        writeExpected expectedPath found.emission noAssociation
        IO.FS.writeFile path (checkModule name text.text title expectedPath)
        let summary := s!"{name}: {text.definitions.length} definitions, {package.bindings.rows.length} external rows, accepted"
        jobs := jobs.push do
          expectAccepted name path ["readback", "admitted_exists"]
          return some summary
        -- The first admitted root (Schnorr) has just one stored definition.
        if printed == 0 then
          jobs := jobs ++ (← prepareFamilyAssociations work package root)
        printed := printed + 1
        if subject.label == "Sumcheck" then
          control := some (name, text.text, subject, root, expectedPath)
    unless admitted == subject.admitted && refused == subject.refused do
      throw (IO.userError
        s!"{subject.label}: {admitted} roots admitted and {refused} not, expected {subject.admitted} and {subject.refused}")
  let some (name, text, subject, root, expectedPath) := control
    | throw (IO.userError "no package for the controls")
  let title := s!"{subject.file}, root {root}"
  let differs := "the printed program differs from the stored program"
  -- A call of a function that the program does not have: the definition does not elaborate.
  let some uncalled := raiseFirst text "abbrev V" "(.call ⟨"
    | throw (IO.userError "the control of elaboration found no call")
  let elabPath := work / "ElaborationControl.lean"
  IO.FS.writeFile elabPath (checkModule name uncalled title expectedPath)
  jobs := jobs.push do
    expectRefused "elaboration control" ["kernel_ok: the kernel reduces the term to an error"] elabPath
    return none
  -- A key changed in the first definition by names: it elaborates, and it is not the source's.
  let some rekeyed := raiseFirst text "abbrev V" ".op ⟨"
    | throw (IO.userError "the control of the stored program found no operation")
  let storedPath := work / "StoredControl.lean"
  IO.FS.writeFile storedPath (checkModule name rekeyed title expectedPath)
  jobs := jobs.push do
    expectRefused "stored control" [differs] storedPath (only := true)
    return none
  -- The package of two rounds compared with the source of one round.
  let other := [("Proof = Sumcheck<10>", "Proof = Sumcheck<1>")]
  let otherState ← compile project subject.file other
  let otherAdmitted ← IO.ofExcept (Written.admitInstance otherState root default)
  let otherExpected := work / "SourceControl.expected.json"
  writeExpected otherExpected otherAdmitted.emission noAssociation
  let sourcePath := work / "SourceControl.lean"
  IO.FS.writeFile sourcePath (checkModule name text title otherExpected)
  jobs := jobs.push do
    expectRefused "source control" [differs] sourcePath (only := true)
    return none
  -- The association alone changed: a claim that the package was not printed with.
  let written := s!"def association : Association := {Written.associationTerm noAssociation}"
  let claimed : Association := { noAssociation with claims := [⟨123⟩] }
  unless (text.splitOn written).length == 2 do
    throw (IO.userError "the control of the association found no association to change")
  let associated := text.replace written
    s!"def association : Association := {Written.associationTerm claimed}"
  let assocPath := work / "AssociationControl.lean"
  IO.FS.writeFile assocPath (checkModule name associated title expectedPath)
  jobs := jobs.push do
    expectRefused "association control" ["the printed association differs from the package's"]
      assocPath (only := true)
    return none
  let lines ← runParallel jobs
  for line? in lines do
    if let some line := line? then IO.println line
  IO.println s!"{printed} printed packages accepted; 4 of 4 controls refused"

end PrintedPackages

def main : IO Unit := do
  let project := (← IO.currentDir) / ".." / ".."
  IO.FS.withTempDir fun work => PrintedPackages.run project work
