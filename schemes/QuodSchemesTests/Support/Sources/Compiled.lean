module

import QuodSchemesTests.Support.Sources.Example
import QuodSchemesTests.Support.WriteNativeCases
public meta import Lean.Compiler.IR.EmitUtil
public meta import Lean.Elab.Command
public meta import QuodSchemesTests.Support.Sources

/-!
# The modules whose functions run

`QuodSchemesTests.Support.Sources` goes through terms. The code that Lean compiles names the
functions that each function calls, so it is another way to the modules of a definition. It leads to
those whose functions run. Each of them is to be among the modules that the terms lead to, and here
they are compared for the command that writes the native cases.

The terms lead to more modules: to what stands in a type alone, and to a function that Lean writes
into the code of its callers.
-/

namespace QuodSchemesTests.Support.Sources

open Lean IR

/-- The modules of the package of a definition whose functions run when it does, in the order of
their names. The definition is named as for `under`. -/
meta def run (root : Name) : IO (Array Name) := do
  let environment ← importModules
    #[{ module := root.getPrefix, importAll := true, isMeta := true }] {}
  let mut code : Std.HashMap Name (ModuleIdx × Decl) := {}
  for index in [0:environment.header.moduleNames.size] do
    for one in declMapExt.getModuleIREntries environment index do
      code := code.insert one.name (index, one)
  let some home := environment.getModuleIdxFor? root
    | throw (.userError s!"{root}: no module declares it")
  let mut waiting := #[root]
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while !waiting.isEmpty do
    let name := waiting.back!
    waiting := waiting.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some (index, one) := code[name]? | throw (.userError s!"{name}: its code is not there")
    if environment.getModulePackageByIdx? index == environment.getModulePackageByIdx? home then
      found := found.insert environment.header.moduleNames[index]!
      waiting := waiting ++ (CollectUsedDecls.collectDecl one environment {}).2.order
  return found.toArray.qsort Name.lt

/-- info: [`Example, `Shown, `Swift] -/
#guard_msgs in
#eval show IO _ from do
  let found ← run `QuodSchemesTests.Support.Sources.Example.root
  return (found.map (·.replacePrefix `QuodSchemesTests.Support.Sources .anonymous)).toList

/-- info: [] -/
#guard_msgs in
#eval show IO _ from do
  let command := `QuodSchemesTests.Support.WriteNativeCases.main
  let found ← under command
  return (← run command).toList.filter (!found.contains ·)

end QuodSchemesTests.Support.Sources
