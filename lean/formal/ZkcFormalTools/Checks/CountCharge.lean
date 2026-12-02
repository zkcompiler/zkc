import Zkc.Frontend.Written.Claim
import Zkc.Frontend.Written.Charge
import Zkc.Frontend.Written.Package
import Zkc.Frontend.Written.Statement
import Zkc.Tests.Frontend.SyntaxHarness
import Zkc.Tests.Frontend.SourceClause
import Zkc.Tests.Frontend.PrintedPackageSupport
import ZkcFormalTests.WrittenSubject
import Zkc.Core.Admission.Theorems
import Zkc.Kernel
import Zkc.Vocabulary.Project

namespace ZkcFormalTools.Checks.CountCharge

open Zkc.Core Zkc.Frontend Zkc.Frontend.Written
open Zkc.Subject (CapTable)
open Zkc.Tests.Frontend Zkc.Tests.Frontend.PrintedPackageSupport
open ZkcFormalTests ZkcFormalTests.WrittenSubject

namespace CountCharge

/-- What the check asserts of what the frontend read of a source of the subject: both goals
select one root; each reads the clause `proves @V NearZero(xs)`, decided by the verifier of the
scheme, on the only port of the protocol; each gives one proof argument, the tolerance; and
the coins draw uniform positions. What the two claim is
one package, and the table of caps of each goal is read with its claim. -/
def reading : Reading where
  goals := ["loose", "strict"]
  ports := #["xs"]
  clause := ⟨"proves", none, "V", "NearZero", ["xs"], []⟩
  operands := #[0]
  arguments := 1

/-- A source of the subject read, with what is asserted of the reading. -/
def read (text : String) : IO Subject := WrittenSubject.read text reading

/-- The root, the verifier and the prover of a subject. -/
def places (s : Subject) : Nat × Nat × Nat :=
  (s.statements.claims.root, s.statements.claims.verifier, s.statements.claims.prover)

/-- The name, the proof arguments and the table of caps of each goal. -/
def tables (s : Subject) : List (String × Array Nat × Option CapTable) :=
  s.goals.map fun goal => (goal.goal, goal.specification, goal.caps)

/-- The stored text of the definitions of the root's own package. -/
def deployed (s : Subject) : IO (List (Nat × String)) := do
  let c ← IO.ofExcept (goalRoot s.text "loose")
  let own := c.emission.package ⟨[], [], [], [], []⟩
  return own.named.definitions.map fun d => (d.key.number, storedDefinition (b := own.bindings) d)

/-- The source with its one occurrence of `before` replaced. -/
def edit (text before after : String) : IO String := replaceOnce text before after

def run (corpus : System.FilePath) (work : System.FilePath) (ctx : Context := {}) : IO Unit := do
  let blocks := readBlocks (← IO.FS.readFile corpus)
  let some source := (blocks.find? (·.id == "N-GL2a")).bind (·.files[0]?)
    | throw (IO.userError "missing the reference case N-GL2a")
  let written ← read source
  unless places written == (1, 1, 0) do
    throw (IO.userError "the root and the roles of the source are not where they were")
  -- The tables of caps, as the frontend read them: the one draw of the root, once, at the
  -- charge of each goal's tolerance.
  unless (tables written).map (·.2.2) ==
      [some ⟨[(.flat ⟨1⟩ [⟨⟨0⟩, 3, 8, 1⟩] [])]⟩, some ⟨[(.flat ⟨1⟩ [⟨⟨0⟩, 3, 4, 1⟩] [])]⟩] do
    throw (IO.userError s!"the tables of caps are not the draw of the root at 3/8 and at 3/4: {repr ((tables written).map (·.2.2))}")

  -- The roster reversed: the verifier is the first role, and the key of the root is as it was.
  let turned ← read (← edit source "protocol Count roles(P, V)" "protocol Count roles(V, P)")
  unless places turned == (1, 0, 1) do
    throw (IO.userError "with the roster reversed the verifier is not the first role")
  unless tables turned == tables written do
    throw (IO.userError "with the roster reversed the goals changed")

  -- The relation changed: the deployed definitions and both tables are what they were, and the
  -- package of the claims has another function for the relation.
  let changed ← read (← edit source "else 1) <= e\n" "else 1) < e\n")
  unless (← deployed changed) == (← deployed written) && tables changed == tables written do
    throw (IO.userError "a change of the relation changed a deployed definition or a table of caps")
  if changed.package == written.package then
    throw (IO.userError "a change of the relation changed nothing in the package of the claims")

  -- Other sizes, read by the frontend alone. With five entries and the tolerance 4 a table
  -- outside the relation has no zero entry, and the charge is zero; with four entries the
  -- ceiling that the source writes is negative, and no charge is read.
  let five ← read (← edit source "scheme Checked = Count<8>:" "scheme Checked = Count<5>:")
  unless ((tables five).map fun (_, _, caps) => caps.map (·.ratio)) == [some 0, some ((3 : Rat) / 5)] do
    throw (IO.userError "the charges of Count<5> are not 0 and 3/5")
  let four ← edit source "scheme Checked = Count<8>:" "scheme Checked = Count<4>:"
  let .error refusal := (goalRoot four "loose").bind (goalClaims · ["loose"])
    | throw (IO.userError "a negative ceiling was read as a charge")
  unless refusal.contains "WK-CHARGE: a charge is not negative" do
    throw (IO.userError s!"Count<4> was refused for another reason: {refusal}")

  -- A goal that states a ceiling is issued at its ceiling, whatever its table adds up to: at the
  -- total of its table, 3/8, and below it, at 1/4, where the fee facts of the row say that the
  -- budget is above the bound (`checks/WrittenFees.lean`).
  let goalLine := "goal loose = soundness(Checked, spec e = 4)"
  for (ceiling, bound) in [(" <= 3/8", (3 : Rat) / 8), (" <= 1/4", (1 : Rat) / 4)] do
    let stated ← read (← edit source goalLine (goalLine ++ ceiling))
    let some goal := stated.goals.find? (·.goal == "loose") | throw (IO.userError "no goal loose")
    unless goal.bound == bound && goal.total == some (3 / 8) do
      throw (IO.userError s!"the goal with the ceiling{ceiling}: bound {goal.bound}, total {goal.total}")
    let issued ← IO.ofExcept (stated.statements.publication "Ceiling")
    unless issued.refusals.isEmpty && issued.published.length == 4 do
      throw (IO.userError s!"the goal with the ceiling{ceiling} is not issued: {issued.refusals}")

  -- The roles exchanged in the source: with `V` the prover of the scheme the verifier is `P`,
  -- and the clause, which `V` decides, is not decided by the verifier of the scheme.
  let exchanged ← edit source "scheme Checked = Count<8>:\n    prover P\n" "scheme Checked = Count<8>:\n    prover V\n"
  match (goalRoot exchanged "loose").bind (goalClaims · ["loose", "strict"]) with
  | .ok _ => throw (IO.userError "a goal whose clause is decided by the prover of its scheme was read")
  | .error why =>
    unless why.contains "GL3" && why.contains "the deciding role of the clause is the verifier of the scheme" do
      throw (IO.userError s!"the scheme with the roles exchanged was refused for another reason: {why}")

  -- The controls of the charge are sources: no caller gives a statement its table. In each the
  -- program is what it was, and the table of caps is another.
  -- The charge below the bound of each tolerance.
  let chargeLine := "        charge sites.z <= 1 - (e + 1) / n\n"
  let small ← read (← edit source chargeLine "        charge sites.z <= 1 - (e + 2) / n\n")
  -- The charge on a draw of a loop that does not run, which is not emitted.
  let elsewhere ← read (← edit
    (← edit source "        guard @V xs[z] == 0\n"
      "        guard @V xs[z] == 0\n        for j in 0..0:\n            y <- draw index<n> from V to P\n")
    chargeLine "        charge sites.y <= 1 - (e + 1) / n\n")
  -- The charge in the contract of another protocol, on its draw of the same name.
  let foreign ← read (← edit (← edit source chargeLine "")
    "    spec for Count:\n"
    ("    protocol Other roles(P, V)(xs: [F; n] @(P, V)):\n        z <- draw index<n> from V to P\n" ++
      "    spec for Other:\n" ++ chargeLine ++ "    spec for Count:\n"))
  for (title, control) in [("below the bound", small), ("on a loop that does not run", elsewhere),
      ("of another protocol", foreign)] do
    unless (← deployed control) == (← deployed written) do
      throw (IO.userError s!"the charge {title}: a deployed definition changed")
    if tables control == tables written then
      throw (IO.userError s!"the charge {title}: the tables of caps are what they were")
  unless (tables small).map (·.2.2) ==
      [some ⟨[(.flat ⟨1⟩ [⟨⟨0⟩, 1, 4, 1⟩] [])]⟩, some ⟨[(.flat ⟨1⟩ [⟨⟨0⟩, 5, 8, 1⟩] [])]⟩] do
    throw (IO.userError "the smaller charge is not 1/4 and 5/8 at the draw")
  for control in [elsewhere, foreign] do
    unless (tables control).all (·.2.2 == some ⟨[(.flat ⟨1⟩ [] [])]⟩) do
      throw (IO.userError s!"a charge that is not on the draw of the root gave a cap: {repr ((tables control).map (·.2.2))}")
  -- A row outside the table of the model, inside the loop of the relation: the power of a field
  -- element, which the standard model gives a constant.
  let uncovered ← WrittenSubject.read
    (← edit source "if xs[i] == 0 then 0 else 1" "if xs[i] ^ 2 == 0 then 0 else 1")
    reading
  match uncovered.statements.publication "UncoveredControl" with
  | .ok _ => throw (IO.userError "issued the goals of an uninterpreted power")
  | .error why => unless why.contains "pow" && why.contains "loose" && why.contains "strict" do
      throw (IO.userError why)

  -- The same rows given to the library without the issuer's filter: the kernel decides the
  -- coverage of each, the views are declared, and the coverage fact and the step to the published
  -- result are not.
  let statements := uncovered.statements
  let data ← IO.ofExcept (statements.dataModule "Uncovered" (SubjectLayout.ofGoals statements.claims))
  let stated ← startLakeLean work "Uncovered.Stated" data (text := false) (ctx := ctx)
  let rows := ["loose", "strict"].map (s!"Uncovered.t.{·}")
  let views ← startLakeLean work "Uncovered.Views"
    ("import Uncovered.Stated\nimport ZkcFormal.Written.Views\n\npublish_views Uncovered.written'subject\n" ++
      "open Lean in\nrun_cmd do\n" ++
      s!"  for row in [{", ".intercalate (rows.map (s!"`{·}"))}] do\n" ++
      "    for name in [`sound.view, `met.view, `installed.view, `sound.view_iff, `met.view_iff, `installed.view_iff] do\n" ++
      "      unless (← getEnv).contains (row ++ name) do throwError \"no {row ++ name}\"\n" ++
      "    for name in [`covered, `sound_of_installed] do\n" ++
      "      if (← getEnv).contains (row ++ name) then throwError \"{row ++ name} is declared\"\n") (text := false) (ctx := ctx)
  let (ok, output) ← finishLean stated
  unless ok do throw (IO.userError s!"the data module of the uncovered rows: {output}")
  let (ok, output) ← finishLean views
  unless ok do throw (IO.userError s!"the views of the uncovered rows: {output}")
  for goal in ["loose", "strict"] do
    unless output.contains s!"publish_views: t.{goal}: the standard interpretation does not cover the stored program of this goal" do
      throw (IO.userError s!"no line for the uncovered row {goal}\n{output}")

end CountCharge

def runWith (ctx : Context := {}) : IO Unit :=
  IO.FS.withTempDir fun work =>
    CountCharge.run "../../language/conformance/layer-b.txt" work ctx

def main : IO Unit := runWith {}

end ZkcFormalTools.Checks.CountCharge
