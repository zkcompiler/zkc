module

public import Lean.Elab.Command
public import Quod.Printer.Source
public meta import Lean.Elab.Command
public meta import Lean.Elab.Import
public meta import Quod.Printer.Source

/-!
What the tests of the printer share. A value is printed when a test is built, and Lean reads the
source again: as a term (`printed%`), or as the declarations of a module (`printed_module`). A test
then compares what was read with the value. `read%` reads another source, for the tests in which one
word of the printed source is changed.

A source with a line that is longer than the printer's width is refused. A line of one word, such as
a number of many digits, cannot be broken and is let pass.
-/

open Lean Elab Meta

namespace QuodTests.Printer

public meta section

/-- Refuses a source with a line that is too long and has more than one word. -/
def withinWidth {m : Type → Type} [Monad m] [MonadError m] (source : String) : m Unit := do
  for line in source.splitOn "\n" do
    if line.length > Quod.Printer.Written.width && line.trimAscii.contains ' ' then
      throwError "the printed source has a line of {line.length} columns:\n{line}\nin\n{source}"

/-- The string that a term computes when the module is built. -/
def computed (term : Term) : TermElabM String := do
  let string := mkConst ``String
  match ← Term.elabTermEnsuringType (← `(by_elab return Lean.mkStrLit $term)) string with
  | .lit (.strVal text) => return text
  | _ => throwError "this term computes no string"

/-- The term of a type that Lean reads in a source. -/
def readTerm (type : Expr) (source : String) : TermElabM Expr := do
  match Parser.runParserCategory (← getEnv) `term source with
  | .error problem => throwError "the source is no term: {problem}\n{source}"
  | .ok term => Term.elabTermEnsuringType term type

/-- Has Lean read the declarations of a printed module. The modules that the source imports are to
be imported where this runs. -/
def readModule (source : String) : Command.CommandElabM Unit := do
  withinWidth source
  let input := Parser.mkInputContext source "<printed>"
  let (header, state, messages) ← Parser.parseHeader input
  if messages.hasErrors then throwError "the head of the printed source is refused:\n{source}"
  let modules := (← getEnv).header.moduleNames
  for imported in headerToImports header do
    unless modules.contains imported.module do
      throwError "the printed source imports {imported.module}, which is not imported here"
  let mut state := state
  repeat
    let scope ← Command.getScope
    let context : Parser.ParserModuleContext := {
      env := ← getEnv
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls }
    let (command, next, messages) := Parser.parseCommand input context state {}
    if messages.hasErrors then throwError "a command of the printed source is refused:\n{source}"
    if Parser.isTerminalCommand command then break
    Command.elabCommand command
    if (← get).messages.hasErrors then throwError "Lean refuses the printed source:\n{source}"
    state := next

end

end QuodTests.Printer

open QuodTests.Printer in
/-- The value that Lean reads in the printed source of a value. -/
elab "printed% " value:term:max : term => do
  let type ← inferType (← Term.elabTermAndSynthesize value none)
  let source ← computed (← `((Quod.Printer.Prints.written $value).text))
  withinWidth source
  readTerm (← instantiateMVars type) source

open QuodTests.Printer in
/-- The value of the expected type that Lean reads in a source, which a term computes when the
module is built. -/
elab "read% " source:term:max : term <= type => do
  readTerm type (← computed source)

/-- The declarations of a printed module, read by Lean in the place of the command. -/
macro "printed_module " source:term:max : command =>
  `(run_cmd QuodTests.Printer.readModule $source)
