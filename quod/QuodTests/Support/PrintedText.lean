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
what the module says besides the values is of the text as well. A test has the text as the numbers
of its characters, and here the kernel finds that these are the characters of the file.
`printed_text` prints the data of a text, has Lean read the module in the place of the command, and
then has the kernel compare.
`exchanged_data` does so for a module in which names stand in the place of each other. The kernel
finds that the text does not give its declarations, and that it does where these names are exchanged
again: every other name of the module has its value.
-/

namespace QuodTests.Printer

@[expose] public section

open Quod.Datum Quod.Frontend

/-- What a definition or a relation gives, beside its name. -/
def defined (one : Definition) : Key × Option Def × Option Resolved :=
  (one.name, one.code, one.linked)

/-- What a text gives, each value beside the name that the text has for it: the kinds of oracle
message, the vocabulary beside the name of the text, the definitions, the protocols, the relations
and the schemes. A scheme stands twice, since a module declares its parts under their names, and the
scheme. With its parts it has what no module declares: its names in the text, and whether the text
gives it out. -/
def named (made : Module) :
    List (Key × KindDecl) × (Key × Vocabulary) × List (Key × Option Def × Option Resolved) ×
      List (Key × Description × Option ResolvedDescription) ×
      List (Key × Option Def × Option Resolved) ×
      List (Key × SchemeDefinition × Scheme) :=
  (made.kinds.map fun one => (one.key, one),
    (made.name, made.vocabulary), made.definitions.map defined,
    made.protocols.map fun one => (one.name, one.code, one.linked),
    made.relations.map fun one => defined one.definition,
    made.schemes.map fun one => (one.name, one, one.toScheme))

/-- The schemes of a text are those that stand in what it gives. -/
theorem schemes_of_named {read : Except Refusal Module} {given}
    (gives : QuodTests.Frontend.valueOf named read = some given) :
    read.map (·.schemes) = .ok (given.2.2.2.2.2.map (·.2.1)) := by
  cases read with
  | error _ => cases gives
  | ok made =>
    cases Option.some.inj gives
    simp [named, Except.map, Function.comp_def]

end

open Lean Elab Command
open Quod.Frontend hiding Module

public meta section

/-- What is read in a text, or why it is refused. -/
abbrev Read := Except Refusal Quod.Frontend.Module

/-- Each name of a pair for the other, and every other name as it is. -/
def exchange (pairs : List (Lean.Name × Lean.Name)) (name : Lean.Name) : Lean.Name :=
  ((pairs ++ pairs.map (·.swap)).lookup name).getD name

/-- What the text gives, as `named` has it, and the same with the declarations of a namespace in the
place of the values, the two names of each pair exchanged. The first is said of a constant, which
holds what the text gives. -/
def sides (constant space : Lean.Name) (read : Read)
    (pairs : List (Lean.Name × Lean.Name) := []) : CommandElabM (Term × Term) := do
  let .ok made := read
    | throwError "the text is refused at {match read with | .error why => why.shown | _ => ""}"
  let key := fun (name : Quod.Datum.Key) => `(key% $(Syntax.mkStrLit (shown name)))
  let at_ := fun (name : Quod.Datum.Key) (part : String) =>
    mkIdent (space ++ exchange pairs (leanName name part))
  let whole := fun (there : Bool) (name : Ident) => if there then `(some $name) else `(none)
  let coded := fun (one : Definition) => do
    `(($(← key one.name), $(← whole one.code.isSome (at_ one.name "code")),
      $(← whole one.linked.isSome (at_ one.name "linked"))))
  let kinds ← made.kinds.toArray.mapM fun one => do
    `(($(← key one.key), $(at_ one.key "kind")))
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
      { stages := $(at_ one.name "stages"), relation := $(at_ one.name "relation")
        choices := $(at_ one.name "choices"), numbers := $numbers, goals := $(at_ one.name "goals")
        name := $(← key one.name), exported := $(quote one.exported)
        protocol := $(← key one.protocol), related := $(← key one.related)
        naturals := [$(← one.naturals.toArray.mapM key),*] },
      $(at_ one.name "scheme")))
  return (← `(QuodTests.Frontend.valueOf QuodTests.Printer.named $(mkCIdent constant)),
    ← `(some ([$kinds,*], ($(← key made.name), $(at_ made.name "vocabulary")), [$definitions,*],
      [$protocols,*], [$relations,*], [$schemes,*])))

/-- Has the kernel find that the two sides are the same, which is a theorem of the name that is
given. -/
def tie (name : Ident) (constant space : Lean.Name) (read : Read)
    (pairs : List (Lean.Name × Lean.Name) := []) : CommandElabM Unit := do
  let (left, right) ← sides constant space read pairs
  elabCommand (← `(theorem $name : $left = $right := by kernel_rfl))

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
  match Quod.Cli.readFile units records file text.toUTF8 with
  | .error problem => throwError problem
  | .ok made =>
    unless Quod.Cli.dataSource made space file text.toUTF8 = module do
      throwError "the module beside {file} is not the one that `just data` writes from it"

/-- The source of the module of a text's data, whose namespace is `Printed`. -/
def sourceOf (read : Read) : String :=
  match read with
  | .error refusal => s!"the text is refused at {refusal.shown}"
  | .ok made => (made.source `Printed []).text

/-- The source of a module in which the two names of each pair stand in the place of each other. -/
def exchangedSource (read : Read) (space : Lean.Name) (pairs : List (Lean.Name × Lean.Name)) :
    String :=
  match read with
  | .error refusal => s!"the text is refused at {refusal.shown}"
  | .ok made =>
    let declarations := made.data.map fun one => { one with name := exchange pairs one.name }
    ({ made.source space [] with declarations } : Quod.Printer.Source).text

end

end QuodTests.Printer

open Lean in
/-- The kernel finds that a text gives, under each of its names, the declarations of a namespace.
This is the theorem `text_gives`. -/
macro "gives_data " read:term:max space:ident : command => do
  let name := quote `text_gives
  `(def text : Except Quod.Frontend.Refusal Quod.Frontend.Module := $read
    run_cmd QuodTests.Printer.tie (Lean.mkIdent $name) ``text $(quote space.getId) $read)

open Lean in
/-- The kernel finds that the numbers which a test has for the text of a file are the characters of
the string that Lean reads there (`include_str`). And it finds that the text, read beside these
units and these records, gives the declarations of a namespace. The module of data beside the file
is the one that is written from it. The file is named from the folder of the test. -/
macro "file_gives_data " file:str units:term:max records:term:max space:ident : command => do
  let path := System.FilePath.mk file.getString
  let name := Syntax.mkStrLit (path.fileName.getD "")
  let beside := Syntax.mkStrLit (path.withFileName "Datum.lean").toString
  `(example : file_characters% $file = (include_str $file).toList.map (·.toNat) := by kernel_rfl
    gives_data (Quod.Frontend.elaborateWith $units (file_characters% $file) $records) $space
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

open Lean in
/-- A module of the data that a text gives in which the two names of each pair stand in the place of
each other, read by Lean below a name. The kernel finds that the text gives other data than the
declarations of the module, and that it gives them with the two names of each pair exchanged. So
these names are all that is wrong in the module. -/
macro "exchanged_data " read:term:max space:ident pairs:term:max : command => do
  let (at_, name) := (quote space.getId, quote (space.getId ++ `exchanged))
  `(printed_module (QuodTests.Printer.exchangedSource $read $at_ $pairs)
    def exchangedText : Except Quod.Frontend.Refusal Quod.Frontend.Module := $read
    run_cmd QuodTests.Printer.untie ``exchangedText $at_ $read
    run_cmd QuodTests.Printer.tie (Lean.mkIdent $name) ``exchangedText $at_ $read $pairs)
