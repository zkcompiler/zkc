module

public import Quod.Cli.Data
public import QuodTests.Support.KernelRfl
public import QuodTests.Support.Printed
public import QuodTests.Support.SourceText
public meta import Quod.Cli.Data
public meta import QuodTests.Support.Printed

/-!
The data of a text and the declarations of a module. `gives_data` has the kernel compare what a text
gives with the declarations of a namespace, each under its name. `printed_text` prints the data of a
text, has Lean read the module in the place of the command, and then has the kernel compare.
-/

namespace QuodTests.Printer

open Lean Elab Quod.Printer

public meta section

/-- The constructor of a value of a module of data. -/
def constructorOf : Datum → Lean.Name
  | .vocabulary _ => ``Datum.vocabulary
  | .definition _ => ``Datum.definition
  | .code _ => ``Datum.code
  | .description _ => ``Datum.description
  | .protocol _ => ``Datum.protocol
  | .stages _ => ``Datum.stages
  | .choices _ => ``Datum.choices
  | .goals _ => ``Datum.goals
  | .digest _ => ``Datum.digest

/-- Has the kernel find that a constant, which is what a text gives, holds the values of the
declarations of a namespace, each under its name and in its place. -/
def tie (constant space : Lean.Name) (read : Except Quod.Frontend.Refusal Quod.Frontend.Module) :
    Command.CommandElabM Unit := do
  match read with
  | .error refusal => throwError "the text is refused at {refusal.shown}"
  | .ok made =>
    let values ← made.data.toArray.mapM fun one =>
      `(term| $(mkCIdent (constructorOf one.value)) $(mkIdent (space ++ one.name)))
    Command.elabCommand (← `(example : QuodTests.Frontend.valueOf
        (fun made => made.data.map Quod.Printer.Declaration.value) $(mkIdent constant) =
          some [$values,*] := by
      kernel_rfl))

/-- The source of the module of a text's data, whose namespace is `Printed`. -/
def sourceOf (read : Except Quod.Frontend.Refusal Quod.Frontend.Module) : String :=
  match read with
  | .error refusal => s!"the text is refused at {refusal.shown}"
  | .ok made => (made.source `Printed []).text

end

end QuodTests.Printer

open Lean in
/-- The kernel finds that the values that a text gives are the declarations of a namespace, each
under its name and in its place. -/
macro "gives_data " read:term:max space:ident : command =>
  `(def text : Except Quod.Frontend.Refusal Quod.Frontend.Module := $read
    run_cmd QuodTests.Printer.tie ``text $(quote space.getId) $read)

open Lean in
/-- The data that a text gives, printed and read by Lean below the name `Printed`. The kernel finds
that the text gives these values. -/
macro "printed_text " read:term:max : command => do
  let space := mkIdent `Printed
  `(printed_module (QuodTests.Printer.sourceOf $read)
    gives_data $read $space)
