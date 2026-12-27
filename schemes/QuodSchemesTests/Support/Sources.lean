module

public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.MetaAttr
public meta import Lean.Compiler.Old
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
* the module of each function that a declaration is compiled as, and of each that this one names. A
  theorem says that the two are equal (`csimp`), or an attribute alone names it (`implemented_by`).
  The term of a `partial` function says nothing of what it computes, and it is compiled as its
  recursion. An instance that Lean derives for a type of trees is `partial`;
* each module that Lean recorded as used where it read such a module. A macro and a coercion leave
  no name in a term, and the record has them. A macro is computed itself, so what is `meta` in a
  module that is used so is gone through as well. The record also has each lemma that a tactic took,
  so it names some modules in vain.

What says how a declaration computes is to be there. In the environment of a module, a definition of
another module that does not show its body stands as an axiom does. No term says what an `extern`
function computes, or what an `opaque` constant is that is compiled as no function, such as a value
that `initialize` makes. Each is refused where it is met, since what it computes with would be left
out in silence.
-/

namespace QuodSchemesTests.Support.Sources

open Lean

/-- For each function that a theorem of some module replaces in compiled code (`csimp`), the
functions that it is replaced by. -/
meta def replacements (environment : Environment) : NameMap (Array Name) := Id.run do
  let mut found : NameMap (Array Name) := {}
  for index in [0:environment.header.moduleNames.size] do
    for entry in Compiler.CSimp.ext.ext.getModuleEntries environment index do
      let one := match entry with
        | .global one | .scoped _ one => one
      found := found.insert one.fromDeclName
        ((found.getD one.fromDeclName #[]).push one.toDeclName)
  return found

/-- What a declaration is compiled as beside its term: its recursion where it is `partial`, and what
`implemented_by` names. -/
meta def implementations (environment : Environment) (name : Name) : Array Name :=
  (Compiler.getImplementedBy? environment name).toArray ++
    #[Compiler.mkUnsafeRecName name].filter environment.contains

/-- The modules of the package of a definition that it rests on, in the order of their names. -/
public meta def modulesUnder (environment : Environment) (root : Name) :
    Except String (Array Name) := do
  let some home := environment.getModuleIdxFor? root | throw s!"{root}: no module declares it"
  let ours := fun index : ModuleIdx =>
    environment.getModulePackageByIdx? index == environment.getModulePackageByIdx? home
  let replaced := replacements environment
  let mut waiting := #[root]
  let mut seen : NameSet := {}
  let mut named : NameSet := {}
  let mut used : NameSet := {}
  while !waiting.isEmpty do
    let name := waiting.back!
    waiting := waiting.pop
    if seen.contains name then continue
    seen := seen.insert name
    let implemented := implementations environment name
    waiting := waiting ++ replaced.getD name #[] ++ implemented
    let some index := environment.getModuleIdxFor? name | throw s!"{name}: no module declares it"
    unless ours index do continue
    let some info := environment.find? name | throw s!"{name}: not in the environment"
    if info matches .thmInfo _ then continue
    if info matches .axiomInfo _ then throw s!"{name}: its body is not in the environment"
    if isExtern environment name || (info matches .opaqueInfo _ && implemented.isEmpty) then
      throw s!"{name}: no term says what it computes"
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
