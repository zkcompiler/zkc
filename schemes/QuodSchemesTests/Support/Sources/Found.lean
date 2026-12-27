module

import QuodSchemesTests.Support.Sources.Example
public meta import Lean.Elab.Command
public meta import QuodSchemesTests.Support.Sources

/-!
# The modules that are found of an example

One way alone leads to each module of the example, whose definition is in `Example`:

* it names a type, and the constructor of the type names one of another module (`Part`). That one is
  written with a notation (`Notation`), which computes with a function of one more module (`Count`);
* it shows a tree by the instance that Lean derives for the type of trees. The instance is
  `partial`, and its recursion takes the instance for a number (`Shown`);
* it takes a coercion (`Coercion`), and calls a function (`Replaced`) that is compiled as another
  one (`Swift`).

What says how something computes is to be there. In the environment of this module the body of the
definition is not to be seen, and no term says what an `extern` function computes, or what
`initialize` makes, as it makes `IO.stdGenRef`. Each is refused, and an `extern` function also where
another one is compiled as it, as `Option.ctorIdx` is.
-/

namespace QuodSchemesTests.Support.Sources

open Lean

/-- info: [`Coercion, `Count, `Example, `Notation, `Part, `Replaced, `Shown, `Swift] -/
#guard_msgs in
#eval show IO _ from do
  let found ← under `QuodSchemesTests.Support.Sources.Example.root
  return (found.map (·.replacePrefix `QuodSchemesTests.Support.Sources .anonymous)).toList

/-- error: QuodSchemesTests.Support.Sources.Example.root: its body is not in the environment -/
#guard_msgs in
#eval show CoreM _ from do
  ofExcept (modulesUnder (← getEnv) ``Example.root)

/--
info: Nat.add: no term says what it computes
IO.stdGenRef: no term says what it computes
getObjTagNat: no term says what it computes
-/
#guard_msgs in
#eval show IO Unit from do
  let environment ← importModules #[{ module := `Init }] {}
  for name in [``Nat.add, ``IO.stdGenRef, ``Option.ctorIdx] do
    if let .error why := modulesUnder environment name then IO.println why

end QuodSchemesTests.Support.Sources
