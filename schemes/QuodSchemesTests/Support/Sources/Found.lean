module

import QuodSchemesTests.Support.Sources.Example
public meta import Lean.Elab.Command
public meta import QuodSchemesTests.Support.Sources

/-!
# The modules that are found of an example

One way alone leads to each module of the example. A definition takes a coercion of another module
(`Coercion`), and names a type whose constructor names a type of a third one (`Part`). That type is
written with a notation (`Notation`), which computes with a function of one more module (`Count`).

In the environment of this module the body of the definition is not to be seen, so it is refused.
-/

namespace QuodSchemesTests.Support.Sources

open Lean

/-- info: [`Coercion, `Count, `Example, `Notation, `Part] -/
#guard_msgs in
#eval show IO _ from do
  let found ← under `QuodSchemesTests.Support.Sources.Example.root
  return (found.map (·.replacePrefix `QuodSchemesTests.Support.Sources .anonymous)).toList

/-- error: QuodSchemesTests.Support.Sources.Example.root: its body is not in the environment -/
#guard_msgs in
#eval show CoreM _ from do
  ofExcept (modulesUnder (← getEnv) ``Example.root)

end QuodSchemesTests.Support.Sources
