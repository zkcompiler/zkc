import Zkc.Tests.Frontend.SyntaxHarness
import Zkc.Tools.Frontend.Generate

/-!
# The generated program of the measurements

It parses, and the printer keeps its tree.
-/

namespace Zkc.Tests.Frontend

open Zkc.Frontend.Syntax

def generatedSuite (getGenerated? : Option (IO (String × Except SyntaxError SourceFile)) := none) :
    TestM Unit := do
  let (text, parsedResult) ← match getGenerated? with
    | some get => liftM get
    | none =>
      let text := Zkc.Tools.Frontend.Generate.program 50000
      pure (text, parseString "generated" text)
  match parsedResult with
  | .error error => failure s!"the generated program is refused: {error.render}"
  | .ok parsed =>
    pass
    note s!"generated program: {(text.splitOn "\n").length - 1} lines, {parsed.tree.items.size} items"
    checkPrinter "generated" parsed

end Zkc.Tests.Frontend
