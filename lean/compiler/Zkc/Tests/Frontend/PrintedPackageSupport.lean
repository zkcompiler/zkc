import Lean.Data.Json
import Zkc.Frontend.Written.Charge
import Zkc.Frontend.Written.Claim
import Zkc.Frontend.Written.Package
import Zkc.Frontend.Driver.Files
import Zkc.Tools.Audit.Axioms

/-!
What a check of a printed package needs beside the package: the roots of a source file as the
frontend admits them, the comparison of a program by names that Lean read from a printed module
with the program that the frontend gave to admission, and the run of Lean on a module with what
is expected of its output.
-/

namespace Zkc.Tests.Frontend.PrintedPackageSupport
open Zkc.Core Zkc.Frontend

/-- A source file, with each of the edits applied where its text occurs exactly once. -/
def source (path : System.FilePath) (edits : List (String × String) := []) : IO SourceInput := do
  let mut text ← IO.FS.readFile path
  for (before, after) in edits do
    unless (text.splitOn before).length == 2 do
      throw (IO.userError s!"{path}: expected exactly one occurrence of {reprStr before}")
    text := text.replace before after
  return ⟨path.toString, Syntax.parseString path.toString text⟩

/-- The compiled state of an example of the project: the entry with its edits, and the modules
it uses from the examples and the libraries. -/
def compile (project : System.FilePath) (file : String) (edits : List (String × String)) :
    IO Compile.State := do
  let entry ← source (project / "examples" / file) edits
  let assembly ← Driver.assembleFiles entry
    [project / "examples", project / "libraries", project / "examples/support"]
  IO.ofExcept (Written.sourceState assembly)

/-- A program over the vocabulary of bindings, over the vocabulary of their rows written out. -/
def atRows : {b : Zkc.Vocabulary.Project.Bindings} → {rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)} →
    {distinct : (rows.map Prod.fst).Nodup} → b.rows = rows → NamedProgram b.vocabulary →
      NamedProgram (Zkc.Vocabulary.Project.Bindings.mk rows distinct).vocabulary
  | ⟨_, _⟩, _, _, rfl, program => program

/-- The program by names and the association of a printed package are those that the frontend
gives to admission for the root: the same external rows, the same definitions, and the
association that the package was printed with. The comparison is of values, so a printer that
wrote a different program or a different association, or lost a part of one, is found here. -/
def expectEmission (title : String) (emission : Emit.RootEmission) (expected : Association)
    {rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)}
    {distinct : (rows.map Prod.fst).Nodup}
    (stored : NamedProgram (Zkc.Vocabulary.Project.Bindings.mk rows distinct).vocabulary)
    (association : Association) : IO Unit := do
  if same : emission.bindings.rows = rows then
    unless decide (atRows (distinct := distinct) same emission.named = stored) do
      throw (IO.userError s!"{title}: the printed program differs from the stored program")
  else
    throw (IO.userError s!"{title}: the printed external rows differ from the bindings")
  unless decide (association = expected) do
    throw (IO.userError s!"{title}: the printed association differs from the package's")

/-- The comparison for a root of an example of the project. -/
def expectStored (project : System.FilePath) (file : String) (edits : List (String × String))
    (root : Nat) (expected : Association) {rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)}
    {distinct : (rows.map Prod.fst).Nodup}
    (stored : NamedProgram (Zkc.Vocabulary.Project.Bindings.mk rows distinct).vocabulary)
    (association : Association) : IO Unit := do
  let state ← compile project file edits
  let admitted ← IO.ofExcept (Written.admitInstance state root default)
  expectEmission s!"{file}, root {root}" admitted.emission expected stored association

/-! ## Independent structural value encoding for printed-package checks

Comparing elaborated `rows`, `stored`, and `association` values against a pre-computed canonical
S-expression serialized by the native test driver avoids re-running the entire frontend compiler
inside Lean's `#eval` interpreter for every printed package, while still verifying value-level
equality independently of the `Written.package` printer. -/

private def encList {α : Type} (f : α → String) (xs : List α) : String :=
  "[" ++ " ".intercalate (xs.map f) ++ "]"

private def encOpt {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some x => s!"(some {f x})"

private def encRepr {α : Type} [Repr α] (x : α) : String :=
  (repr x).pretty 1000000000

mutual
  private def encTy {K : Type} (f : K → String) : Ty K → String
    | .bool => "bool"
    | .nat => "nat"
    | .fin n => s!"(fin {n})"
    | .seq item size => s!"(seq {encTy f item} {encOpt toString size})"
    | .tuple items => s!"(tuple {encTys f items})"
    | .record key lin fields => s!"(record {key.number} {lin} {encTys f fields})"
    | .variant key alts => s!"(variant {key.number} {encTys f alts})"
    | .nominal k => s!"(nom {f k})"
    | .sealed name representation => s!"(sealed {name.number} {encTy f representation})"

  private def encTys {K : Type} (f : K → String) : Tys K → String
    | .nil => "nil"
    | .cons h t => s!"(cons {encTy f h} {encTys f t})"
end

private def encLinkedTy : Zkc.Vocabulary.Project.LinkedType → String :=
  encTy fun
    | .inl k => s!"(std {encRepr k})"
    | .inr p => s!"(prj {encRepr p})"

private def encRows (rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)) :
    String :=
  encList (fun (name, sig) =>
    s!"({encRepr name} {encList encLinkedTy sig.inputs} {encList encLinkedTy sig.outputs})") rows

private def encRowKey : Sum Zkc.Vocabulary.RowKey Zkc.Vocabulary.Project.PrimitiveName → String
  | .inl k => s!"(std {encRepr k})"
  | .inr p => s!"(prj {encRepr p})"

private def encLawKey : Zkc.Vocabulary.LawKey → String
  | .uniform t => s!"(uniform {encTy encRepr t})"

private def encLocalRaw {b : Zkc.Vocabulary.Project.Bindings} : LocalRaw b.vocabulary → String
  | .row k => s!"(row {encRowKey k})"
  | .owned n ts ns => s!"(owned {encRepr n} {encList encLinkedTy ts} {encList toString ns})"
  | .literal t ds => s!"(lit {encLinkedTy t} {encList toString ds})"
  | .call k => s!"(call {k.number})"

private def encGivenKind {b : Zkc.Vocabulary.Project.Bindings} : GivenKind b.vocabulary → String
  | .coin law => s!"(coin {encLawKey law})"
  | .request s => s!"(req {s.number})"

private def encEventClass {b : Zkc.Vocabulary.Project.Bindings} : EventClass b.vocabulary → String
  | .flow kind g gs => s!"(flow {encRepr kind} {g} {encList toString gs})"
  | .given kind o hs => s!"(given {encGivenKind kind} {o} {encList toString hs})"

private def encProtocolRaw {b : Zkc.Vocabulary.Project.Bindings} : ProtocolRaw b.vocabulary → String
  | .compute rs o => s!"(compute {encList toString rs} {encLocalRaw o})"
  | .event cls t => s!"(event {encEventClass cls} {encLinkedTy t})"
  | .narrow rs => s!"(narrow {encList toString rs})"
  | .apply k rs => s!"(apply {k.number} {encList toString rs})"

private def encLTy {b : Zkc.Vocabulary.Project.Bindings} (t : LTy b.vocabulary) : String :=
  s!"(lty {encLinkedTy t.ty} {encList toString t.holders})"

private def encOperand : Operand Empty → String
  | .arg p => s!"(arg {p})"
  | .apply w _ => nomatch w

private def encRequirement : Requirement Empty → String
  | .le a b => s!"(le {encOperand a} {encOperand b})"
  | .lt a b => s!"(lt {encOperand a} {encOperand b})"
  | .atLeast a n => s!"(atLeast {encOperand a} {n})"
  | .below a n => s!"(below {encOperand a} {n})"
  | .exactly a n => s!"(exactly {encOperand a} {n})"
  | .difference a b n => s!"(diff {encOperand a} {encOperand b} {n})"
  | .holds a => s!"(holds {encOperand a})"
  | .bounded a => s!"(bounded {encOperand a})"

mutual
  private def encExpr {Raw : Type} (f : Raw → String) : BodyAnalysis.Expr Raw → String
    | .arg p => s!"(arg {p})"
    | .apply w ops r => s!"(app {f w} {encExprs f ops} {r})"

  private def encExprs {Raw : Type} (f : Raw → String) : BodyAnalysis.Exprs Raw → String
    | .nil => "nil"
    | .cons h t => s!"(cons {encExpr f h} {encExprs f t})"
end

private def encHeaderClause {b : Zkc.Vocabulary.Project.Bindings} : HeaderClause b.vocabulary → String
  | .positional r => s!"(pos {encRequirement r})"
  | .assertion c => s!"(assert {encExpr encLocalRaw c.assertion} {encOpt (encExpr encLocalRaw) c.staticBound})"

private def encHeaderSummary {b : Zkc.Vocabulary.Project.Bindings} (s : HeaderSummary b.vocabulary) : String :=
  s!"(sum {encList encHeaderClause s.requires} {encList encHeaderClause s.ensures})"

private def encStaticRegion : BodyAnalysis.StaticRegion → String
  | .root => "root"
  | .body p o k => s!"(body {encStaticRegion p} {o} {k.number})"
  | .otherwise p o k => s!"(else {encStaticRegion p} {o} {k.number})"
  | .arm p o => s!"(arm {encStaticRegion p} {o})"
  | .block p o k n => s!"(block {encStaticRegion p} {o} {k.number} {n})"

private def encAnnotationSite : BodyAnalysis.AnnotationSite → String
  | .instruction c k => s!"(instr {encStaticRegion c.enclosing} {c.ordinal} {k.number})"
  | .block c k n => s!"(blk {encStaticRegion c.enclosing} {c.ordinal} {k.number} {n})"

private def encAnnotation {b : Zkc.Vocabulary.Project.Bindings} : BodyAnalysis.Annotation (LocalRaw b.vocabulary) → String
  | .invariant us as => s!"(inv {encList toString us} {encList (encExpr encLocalRaw) as})"
  | .step l ns => s!"(step {l} {encList toString ns})"
  | .fact us a => s!"(fact {encList toString us} {encExpr encLocalRaw a})"

mutual
  private def encInstr {Op Who : Type} (fOp : Op → String) (fWho : Who → String) : Instruction Op Who → String
    | .op k rs o os => s!"(op {k.number} {encList toString rs} {fOp o} {encList toString os})"
    | .guard k w c r => s!"(guard {k.number} {fWho w} {c} {encRepr r})"
    | .choose k w c rs t f => s!"(choose {k.number} {fWho w} {c} {encList toString rs} {encRegion fOp fWho t} {encRegion fOp fWho f})"
    | .cases k w s rs as => s!"(cases {k.number} {fWho w} {s} {encList toString rs} {encRegions fOp fWho as})"
    | .loop k w t cs rs b => s!"(loop {k.number} {fWho w} {encRepr t} {encList toString cs} {encList toString rs} {encRegion fOp fWho b})"
    | .block k n rs b => s!"(block {k.number} {n} {encList toString rs} {encRegion fOp fWho b})"
    | .attempt k w rs b => s!"(attempt {k.number} {fWho w} {encList toString rs} {encRegion fOp fWho b})"

  private def encInstrs {Op Who : Type} (fOp : Op → String) (fWho : Who → String) : List (Instruction Op Who) → String
    | [] => "[]"
    | i :: is => s!"({encInstr fOp fWho i} {encInstrs fOp fWho is})"

  private def encRegion {Op Who : Type} (fOp : Op → String) (fWho : Who → String) : Region Op Who → String
    | .mk ins body exit => s!"(reg {encList toString ins} {encInstrs fOp fWho body} {encList toString exit})"

  private def encRegions {Op Who : Type} (fOp : Op → String) (fWho : Who → String) : List (Region Op Who) → String
    | [] => "[]"
    | r :: rs => s!"({encRegion fOp fWho r} {encRegions fOp fWho rs})"
end

private def encDefinition {b : Zkc.Vocabulary.Project.Bindings} : Definition b.vocabulary → String
  | .fn k ins outs cs sum body notes =>
    s!"(fn {k.number} {encList encLinkedTy ins} {encList encLinkedTy outs} {cs} {encHeaderSummary sum} " ++
    s!"{encRegion encLocalRaw (fun _ => "()") body} " ++
    s!"{encList (fun (s, a) => s!"({encAnnotationSite s} {encAnnotation a})") notes})"
  | .protocol k rs ins outs body =>
    s!"(proto {k.number} {rs} {encList encLTy ins} {encList encLTy outs} " ++
    s!"{encRegion encProtocolRaw (encList toString) body})"

private def encProgram {b : Zkc.Vocabulary.Project.Bindings} (p : NamedProgram b.vocabulary) : String :=
  encList encDefinition p.definitions

private def encAssociation (a : Association) : String :=
  let encFam (f : FamilyApplication) := s!"({f.generic.number} {encList encRepr f.arguments} {f.definition.number})"
  let encRel (r : RelationBinding) :=
    s!"({r.relation.number} {encList (toString ∘ Key.number) r.binders} {encList (toString ∘ Key.number) r.statement} {encList (toString ∘ Key.number) r.witness})"
  s!"(assoc {encList encFam a.families} {encList encRel a.relations} " ++
  s!"{encList (fun (x, y) => s!"({x.number} {y.number})") a.interpretations} " ++
  s!"{encList (toString ∘ Key.number) a.claims} {encList (toString ∘ Key.number) a.specifications})"

/-- Serialize the expected bindings, stored program, and association of an emitted root for
subsequent verification inside a `lean` subprocess without recompiling the frontend. -/
def writeExpected (path : System.FilePath) (emission : Emit.RootEmission) (expected : Association) :
    IO Unit := do
  let payload := Lean.Json.arr #[
    Lean.Json.str (encRows emission.bindings.rows),
    Lean.Json.str (encProgram emission.named),
    Lean.Json.str (encAssociation expected)]
  IO.FS.writeFile path payload.compress

/-- Compare the elaborated bindings, stored program, and association against the pre-serialized
values written by `writeExpected`. -/
def expectWritten (title : String) (expectedPath : System.FilePath)
    {rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)}
    {distinct : (rows.map Prod.fst).Nodup}
    (stored : NamedProgram (Zkc.Vocabulary.Project.Bindings.mk rows distinct).vocabulary)
    (association : Association) : IO Unit := do
  let raw ← IO.FS.readFile expectedPath
  let json ← IO.ofExcept (Lean.Json.parse raw)
  let #[expRows, expProg, expAssoc] ← IO.ofExcept (Lean.fromJson? (α := Array String) json)
    | throw (IO.userError s!"{title}: malformed expected-values file {expectedPath}")
  unless encRows rows == expRows do
    throw (IO.userError s!"{title}: the printed external rows differ from the bindings")
  unless encProgram stored == expProg do
    throw (IO.userError s!"{title}: the printed program differs from the stored program")
  unless encAssociation association == expAssoc do
    throw (IO.userError s!"{title}: the printed association differs from the package's")

/-- The root that a soundness goal of a source selects, the source given as text. -/
def goalRoot (text goal : String) : Except String Written.AdmittedRoot :=
  Written.admitSoundnessGoal
    (Id.run <| assemble #[⟨"source.zkc", Syntax.parseString "source.zkc" text⟩] fun _ => pure none) goal

/-- The comparison for the root that a soundness goal of a source selects. -/
def expectGoalRoot (text goal : String) (expected : Association)
    {rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)}
    {distinct : (rows.map Prod.fst).Nodup}
    (stored : NamedProgram (Zkc.Vocabulary.Project.Bindings.mk rows distinct).vocabulary)
    (association : Association) : IO Unit := do
  let admitted ← IO.ofExcept (goalRoot text goal)
  expectEmission s!"goal {goal}" admitted.emission expected stored association

/-- The comparison for the package of what soundness goals of one scheme of a source claim: the
printed program is the one that the frontend emits for the claims, and its first definitions
are, one for one, those of the package of the goals' root alone. So what a module states of
the deployed definitions of the claims' package is stated of the deployed package. -/
def expectGoalClaims (text : String) (goals : List String) (expected : Association)
    {rows : List (Zkc.Vocabulary.Project.PrimitiveName × Zkc.Vocabulary.Project.PrimitiveSignature)}
    {distinct : (rows.map Prod.fst).Nodup}
    (stored : NamedProgram (Zkc.Vocabulary.Project.Bindings.mk rows distinct).vocabulary)
    (association : Association) : IO Unit := do
  let some first := goals.head? | throw (IO.userError "no goal")
  let admitted ← IO.ofExcept (goalRoot text first)
  let claims ← IO.ofExcept (Written.goalClaims admitted goals)
  expectEmission s!"the claims of {goals}" claims.emission expected stored association
  if same : admitted.emission.bindings.rows = rows then
    let deployed := (atRows (distinct := distinct) same admitted.emission.named).definitions
    unless decide (stored.definitions.take deployed.length = deployed) do
      throw (IO.userError s!"the claims of {goals}: their first definitions are not the deployed ones")
  else
    throw (IO.userError (s!"the claims of {goals} link a primitive that the deployed definitions " ++
      "do not: the two packages are over two vocabularies, and they are not compared yet"))

/-! ## Lean on a module -/

/-- A string as Lean writes it. -/
def literal (text : String) : String := reprStr text

/-- Lean's output on a module, and whether it ended without an error. -/
def runLean (path : System.FilePath) (options : Array String := #[]) : IO (Bool × String) := do
  let out ← IO.Process.output { cmd := "lean", args := options.push path.toString }
  return (out.exitCode == 0, out.stdout ++ out.stderr)

/-- The axioms that Lean's output says a theorem rests on, when the output has them. -/
def axiomsOf (theorem_ output : String) : Option (List String) :=
  if output.contains s!"'{theorem_}' does not depend on any axioms" then some []
  else match output.splitOn s!"'{theorem_}' depends on axioms: [" with
    | _ :: after :: _ => some ((((after.splitOn "]").headD "").splitOn ",").map fun name =>
        String.ofList (name.toList.filter (!·.isWhitespace)))
    | _ => none

/-- How often Lean's output reports the axioms of a theorem. A check asks for each report once,
so one line is Lean's; a second line was printed by something else. -/
def axiomReports (theorem_ output : String) : Nat :=
  ((output.splitOn s!"'{theorem_}' does not depend on any axioms").length - 1) +
    ((output.splitOn s!"'{theorem_}' depends on axioms: [").length - 1)

/-- What is expected of an accepted module: Lean ends without an error, nothing in it is left
to `sorry`, and each of the theorems is reported once and rests on the allowed axioms at
most. -/
def acceptedOutput (name : String) (ok : Bool) (output : String) (theorems : List String) :
    IO Unit := do
  let allowed := Zkc.Tools.Audit.allowedAxiomNames
  unless ok do throw (IO.userError s!"{name}: Lean refused the module\n{output}")
  -- Lean's own words for the two, and not a search for `sorry`: a name of a source or of a
  -- text may contain it, and what Lean prints of such a name is no placeholder
  if output.contains "declaration uses `sorry`" then
    throw (IO.userError s!"{name}: the module uses sorry")
  if output.contains "PANIC at " then
    throw (IO.userError s!"{name}: Lean panicked on the module\n{output}")
  for theorem_ in theorems do
    unless axiomReports s!"{name}.{theorem_}" output ≤ 1 do
      throw (IO.userError s!"{name}: the axioms of {theorem_} are reported more than once")
    match axiomsOf s!"{name}.{theorem_}" output with
    | some found =>
      unless found.all allowed.contains do
        throw (IO.userError s!"{name}: {theorem_} rests on {found}, beyond {allowed}")
    | none => throw (IO.userError s!"{name}: the axioms of {theorem_} are not printed\n{output}")

/-- What is expected of a refused module: Lean ends with an error, and its output has each of
the texts expected of the control. With `only`, the module has exactly one error for each
text. -/
def refusedOutput (name : String) (ok : Bool) (output : String) (expected : List String)
    (only := false) : IO Unit := do
  if ok then throw (IO.userError s!"{name}: Lean accepted a control that must be refused")
  let errors := (output.splitOn "error").length - 1
  unless expected.all (fun text => output.contains text) && (!only || errors == expected.length) do
    throw (IO.userError s!"{name}: the control was refused for another reason\n{output}")

/-- The imports of a module with a printed package and others, and the namespace that the
package is read in. -/
def packageHeader (others : List String) : String :=
  String.join ((Written.packageImports ++ others).map (s!"import {·}\n")) ++ "\nopen Zkc.Core\n"

/-- The module in which Lean reads the source of a subject again: the printed package of what
its goals claim, and the frontend run on the source, whose program by names and whose
association are compared with those that the package states. -/
def comparisonModule (name source : String) (goals : List String) (package : String) : String :=
  packageHeader ["Zkc.Tests.Frontend.PrintedPackageSupport"] ++ s!"namespace {name}\n" ++ package ++
  s!"#eval Zkc.Tests.Frontend.PrintedPackageSupport.expectGoalClaims {literal source} " ++
  s!"{reprStr goals} ({Written.associationTerm ⟨[], [], [], [], []⟩}) stored association\n" ++
  s!"end {name}\n"

/-- A control: Lean refused the module, and of `theorems` those that are left unproved, itself
or by what they use, are the expected ones. `name` is the name space of the theorems. -/
def expectUnprovedIn (title name : String) (theorems : List String)
    (ok : Bool) (output : String) (expected : List String) : IO Unit := do
  if ok then throw (IO.userError s!"{title}: Lean accepted a control that must be refused")
  for theorem_ in theorems do
    unless axiomReports s!"{name}.{theorem_}" output ≤ 1 do
      throw (IO.userError s!"{title}: the axioms of {theorem_} are reported more than once")
  let unproved := theorems.filter fun theorem_ =>
    ((axiomsOf s!"{name}.{theorem_}" output).getD ["sorryAx"]).contains "sorryAx"
  unless unproved.all expected.contains && expected.all unproved.contains do
    throw (IO.userError s!"{title}: unproved are {unproved}, expected {expected}\n{output}")

/-- A text with its one occurrence of `before` replaced. A control alters a text at a place; an
alteration that no longer finds its place is an error, and not a control that alters nothing. -/
def replaceOnce (text before after : String) : IO String := do
  unless (text.splitOn before).length == 2 do
    throw (IO.userError s!"expected one occurrence of `{before}`")
  return text.replace before after

/-- A control is refused at the places that are named and at no other: Lean's output has as many
errors as there are places, and the text of each. -/
def expectPlacesIn (title output : String) (places : List String) : IO Unit := do
  let errors := (output.splitOn "error:").length - 1
  unless errors == places.length do
    throw (IO.userError s!"{title}: refused at {errors} places, not at {places.length}\n{output}")
  for place in places do
    unless output.contains place do
      throw (IO.userError s!"{title}: not refused at `{place}`\n{output}")

/-- The lines of Lean's output that begin an error's diagnostic (`<file>.lean:<line>:<column>:
error`). The text of one diagnostic can hold the word itself ("Full error:"), which a count of
the text `error:` takes for a second error. -/
def errorLines (output : String) : List String :=
  (output.splitOn "\n").filter fun line =>
    match line.splitOn ": error" with
    | position :: _ :: _ =>
      match position.splitOn ".lean:" with
      | [_, place] => (place.splitOn ":").all fun part => !part.isEmpty && part.all Char.isDigit
      | _ => false
    | _ => false

/-- Whether each of `places` is in an error line of its own among `errors`. -/
def placedApart : List String → List String → Bool
  | [], _ => true
  | place :: rest, errors => errors.any fun error => error.contains place && placedApart rest (errors.erase error)

/-- Lean refuses the module with as many errors as there are `places`, each place in an error line
of its own. -/
def expectErrorsAt (title : String) (ok : Bool) (output : String) (places : List String) : IO Unit := do
  if ok then throw (IO.userError s!"{title}: Lean accepted the module\n{output}")
  let errors := errorLines output
  unless errors.length == places.length do
    throw (IO.userError s!"{title}: refused at {errors.length} places, not at {places.length}\n{output}")
  for place in places do
    unless errors.any (·.contains place) do
      throw (IO.userError s!"{title}: not refused at `{place}`\n{output}")
  unless placedApart places errors do
    throw (IO.userError s!"{title}: one error answers two of the expected places\n{output}")

/-- Lean accepts the module, and each of its theorems rests on the allowed axioms at most. -/
def expectAccepted (name : String) (path : System.FilePath) (theorems : List String) :
    IO Unit := do
  let (ok, output) ← runLean path
  acceptedOutput name ok output theorems

/-- Lean refuses the module, for the reasons expected of the control. -/
def expectRefused (name : String) (expected : List String) (path : System.FilePath)
    (only := false) : IO Unit := do
  let (ok, output) ← runLean path
  refusedOutput name ok output expected only

end Zkc.Tests.Frontend.PrintedPackageSupport
