module

public meta import Lean.Compiler.MetaAttr
public meta import Lean.Compiler.ModPkgExt
public meta import Lean.ExtraModUses
public meta import Lean.Util.FoldConsts

/-!
# The modules that a definition rests on

`modulesUnder` finds the modules of this package that hold what a definition is computed with. The
index of the native cases is of these, for the command that writes the cases.

They are read off the terms that Lean made and not off the sources:

* the module of each declaration that the definition names, in its type or in its value, and of each
  that one of these names in turn. A theorem computes nothing, so it is left out with what it names;
* each module that Lean recorded as used where it read such a module. A macro and a coercion leave
  no name in a term, and the record has them. A macro is computed itself, so what is `meta` in a
  module that is used so is gone through as well. The record also has each lemma that a tactic took,
  so it names some modules in vain.

The environment is to hold every body. In that of a module, a definition of another module that does
not show its body stands as an axiom does. One is refused where it is met, since what its body names
would be left out in silence.
-/

namespace QuodSchemesTests.Support.Sources

open Lean

/-- The modules of the package of a definition that it rests on, in the order of their names. -/
public meta def modulesUnder (environment : Environment) (root : Name) :
    Except String (Array Name) := do
  let some home := environment.getModuleIdxFor? root | throw s!"{root}: no module declares it"
  let ours := fun index : ModuleIdx =>
    environment.getModulePackageByIdx? index == environment.getModulePackageByIdx? home
  let mut waiting := #[root]
  let mut seen : NameSet := {}
  let mut named : NameSet := {}
  let mut used : NameSet := {}
  while !waiting.isEmpty do
    let name := waiting.back!
    waiting := waiting.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some index := environment.getModuleIdxFor? name | throw s!"{name}: no module declares it"
    unless ours index do continue
    let some info := environment.find? name | throw s!"{name}: not in the environment"
    if info matches .thmInfo _ then continue
    if info matches .axiomInfo _ then throw s!"{name}: its body is not in the environment"
    waiting := waiting ++ info.getUsedConstantsAsSet.toArray
    let module := environment.header.moduleNames[index]!
    if named.contains module then continue
    named := named.insert module
    for use in getExtraModUses environment index do
      let some place := environment.getModuleIdx? use.module
        | throw s!"{module}: it uses {use.module}, which is not in the environment"
      if used.contains use.module || !ours place then continue
      used := used.insert use.module
      waiting := waiting ++
        environment.header.moduleData[place]!.constNames.filter (isMarkedMeta environment)
  return (named ++ used).toArray.qsort Name.lt

/-- The same of a definition whose name is that of its module with one part more, as the `main` of a
command is named. The module is loaded with every body. -/
public meta def under (root : Name) : IO (Array Name) := do
  IO.ofExcept (modulesUnder (← importModules #[{ module := root.getPrefix }] {}) root)

end QuodSchemesTests.Support.Sources
