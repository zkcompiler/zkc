module

import Demonstrandum.Source.Unsized.Relations
import Demonstrandum.Source.Unsized.Speaking.Typed
import Demonstrandum.Statement.Published.Goal
public meta import Lean.Elab.Command
public meta import Quod.Cli.Rules.Phrase

/-!
# The words of Lean where printed modules are read

Nothing is printed of a function of a text whose name is a word of Lean. The printer has these words
in a list (`Quod.Cli.Rules.leanWords`), and the libraries below the modules that a printed module
imports add to those of Lean. So the list is compared with the words that Lean has in a module that
imports these.
-/

open Lean in
run_cmd
  let isName (word : String) : Bool :=
    word.front.isAlpha && word.all fun letter => letter.isAlpha || letter.isDigit
  let here := (Parser.getTokenTable (← getEnv)).values.toList.filter isName
  let missing := here.filter (!Quod.Cli.Rules.leanWords.contains ·)
  unless missing.isEmpty do
    throwError "the printer does not have these words of Lean: {missing}"
