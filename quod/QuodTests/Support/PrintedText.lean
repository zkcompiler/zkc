module

public import Quod.Cli.Data
public import QuodTests.Support.KernelRfl
public import QuodTests.Support.Printed
public import QuodTests.Support.SourceText
public meta import Quod.Cli.Write
public meta import QuodTests.Support.Printed

/-!
The data of a text and the declarations of a module. The kernel compares what a text gives with the
declarations of a namespace, under the names that the text itself has: the statement says of each
name of the text, beside that name, which declarations hold its values. It speaks of nothing that
prints, so a module in which a name stands above the value of another is refused.

`gives_data` has the kernel compare. `file_gives_data` does so for the text of a file and the module
beside it, and asks that this module is, word for word, the one that is written from the text. So
what the module says besides the values is of the text as well. `printed_text` prints the data of a
text, has Lean read the module in the place of the command, and then has the kernel compare, and
`refuses_data` asks that the two are not the same.
-/

namespace QuodTests.Printer

@[expose] public section

open Quod.Datum Quod.Frontend

/-- What a definition or a relation gives, beside its name. -/
def defined (one : Definition) : Key × Option Def × Option Resolved :=
  (one.name, one.code, one.linked)

/-- What a text gives, each value beside the name that the text has for it: the vocabulary beside
the name of the text, the definitions, the protocols, the relations and the schemes. A scheme stands
twice, since a module declares its parts under their names, and the scheme. -/
def named (made : Module) :
    (Key × Vocabulary) × List (Key × Option Def × Option Resolved) ×
      List (Key × Description × Option ResolvedDescription) ×
      List (Key × Option Def × Option Resolved) ×
      List (Key × Scheme × Scheme) :=
  ((made.name, made.vocabulary), made.definitions.map defined,
    made.protocols.map fun one => (one.name, one.code, one.linked),
    made.relations.map fun one => defined one.definition,
    made.schemes.map fun one => (one.name, one.toScheme, one.toScheme))

end

open Lean Elab Command
open Quod.Frontend hiding Module

public meta section

/-- What is read in a text, or why it is refused. -/
abbrev Read := Except Refusal Quod.Frontend.Module

/-- What the text gives, as `named` has it, and the same with the declarations of a namespace in the
place of the values. The first is said of a constant, which holds what the text gives. -/
def sides (constant space : Lean.Name) (read : Read) : CommandElabM (Term × Term) := do
  let .ok made := read
    | throwError "the text is refused at {match read with | .error why => why.shown | _ => ""}"
  let key := fun (name : Quod.Datum.Key) => `(key% $(Syntax.mkStrLit (shown name)))
  let at_ := fun (name : Quod.Datum.Key) (part : String) => mkIdent (space ++ leanName name part)
  let whole := fun (there : Bool) (name : Ident) => if there then `(some $name) else `(none)
  let coded := fun (one : Definition) => do
    `(($(← key one.name), $(← whole one.code.isSome (at_ one.name "code")),
      $(← whole one.linked.isSome (at_ one.name "linked"))))
  let definitions ← made.definitions.toArray.mapM coded
  let protocols ← made.protocols.toArray.mapM fun one => do
    `(($(← key one.name), $(at_ one.name "description"),
      $(← whole one.linked.isSome (at_ one.name "linked"))))
  let relations ← made.relations.toArray.mapM (coded ·.definition)
  let schemes ← made.schemes.toArray.mapM fun one => do
    -- The module says no numbers where a scheme has none (`SchemeDefinition.data`).
    let numbers ← if one.data.any (·.name = leanName one.name "numbers") then
      `($(at_ one.name "numbers")) else `([])
    `(($(← key one.name),
      ⟨$(at_ one.name "stages"), $(at_ one.name "relation"), $(at_ one.name "choices"), $numbers,
        $(at_ one.name "goals")⟩,
      $(at_ one.name "scheme")))
  return (← `(QuodTests.Frontend.valueOf QuodTests.Printer.named $(mkCIdent constant)),
    ← `(some (($(← key made.name), $(at_ made.name "vocabulary")), [$definitions,*],
      [$protocols,*], [$relations,*], [$schemes,*])))

/-- Has the kernel find that the two sides are the same. -/
def tie (constant space : Lean.Name) (read : Read) : CommandElabM Unit := do
  let (left, right) ← sides constant space read
  elabCommand (← `(example : $left = $right := by kernel_rfl))

/-- Has the kernel find that the two sides are not the same. -/
def untie (constant space : Lean.Name) (read : Read) : CommandElabM Unit := do
  let (left, right) ← sides constant space read
  liftTermElabM do
    let left ← instantiateMVars (← Term.elabTermAndSynthesize left none)
    let right ← instantiateMVars (← Term.elabTermAndSynthesize right (← Meta.inferType left))
    match Kernel.isDefEq (← getEnv) {} left right with
    | .ok false => return
    | .ok true => throwError "the text gives the declarations of {space}"
    | .error problem => throwError problem.toMessageData {}

/-- Refuses a module that is not, word for word, the one that is written from the text of a file. -/
def asWritten (units : List Quod.Datum.UnitData) (records : List Quod.Datum.UnitRecord)
    (space : Lean.Name) (file text module : String) : CommandElabM Unit := do
  match Quod.Cli.printed units records space file text.toUTF8 with
  | .error problem => throwError problem
  | .ok source =>
    unless source = module do
      throwError "the module beside {file} is not the one that `just data` writes from it"

/-- The source of the module of a text's data, whose namespace is `Printed`. -/
def sourceOf (read : Read) : String :=
  match read with
  | .error refusal => s!"the text is refused at {refusal.shown}"
  | .ok made => (made.source `Printed []).text

end

end QuodTests.Printer

open Lean in
/-- The kernel finds that a text gives, under each of its names, the declarations of a namespace. -/
macro "gives_data " read:term:max space:ident : command =>
  `(def text : Except Quod.Frontend.Refusal Quod.Frontend.Module := $read
    run_cmd QuodTests.Printer.tie ``text $(quote space.getId) $read)

open Lean in
/-- The kernel finds that a text gives other data than the declarations of a namespace. -/
macro "refuses_data " read:term:max space:ident : command =>
  `(def refused : Except Quod.Frontend.Refusal Quod.Frontend.Module := $read
    run_cmd QuodTests.Printer.untie ``refused $(quote space.getId) $read)

open Lean in
/-- The kernel finds that the text of a file, read beside these units and these records, gives the
declarations of a namespace, and the module of data beside the file is the one that is written from
it. The file is named from the folder of the test. -/
macro "file_gives_data " file:str units:term:max records:term:max space:ident : command => do
  let path := System.FilePath.mk file.getString
  let name := Syntax.mkStrLit (path.fileName.getD "")
  let beside := Syntax.mkStrLit (path.withFileName "Datum.lean").toString
  `(gives_data (Quod.Frontend.elaborateWith $units (file_characters% $file) $records) $space
    run_cmd
      QuodTests.Printer.asWritten $units $records $(quote space.getId) $name
        (include_str $file) (include_str $beside))

open Lean in
/-- The data that a text gives, printed and read by Lean below the name `Printed`. The kernel finds
that the text gives these values. -/
macro "printed_text " read:term:max : command => do
  let space := mkIdent `Printed
  `(printed_module (QuodTests.Printer.sourceOf $read)
    gives_data $read $space)
