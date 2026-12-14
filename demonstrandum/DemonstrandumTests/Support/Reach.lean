module

public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
A command for the tests of what a definition reaches: the modules of the declarations that its
statement and its body name, and theirs in turn. A module is the unit since a recursion is
compiled to declarations of its own, which the names of its functions do not show. It asks the
environment after a build and reads no source. A body that a module does not publish is not
seen by a module that imports it, so a test of what is not reached holds a control of what
is.
-/

open Lean Elab Command

/-- The declarations reached from a list of names still to visit, with those seen so far: each
name, and what its type and its value name. One name is visited for each unit of fuel; none
where the fuel ends first. -/
meta def reachFrom (environment : Environment) : Nat → List Name → NameSet → Option NameSet
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, name :: rest, seen =>
    if seen.contains name then reachFrom environment fuel rest seen
    else
      match environment.find? name with
      | none => reachFrom environment fuel rest (seen.insert name)
      | some info =>
        reachFrom environment fuel (info.getUsedConstantsAsSet.toList ++ rest) (seen.insert name)

/-- Lists, of the modules before `from`, the ones that hold a declaration that the
declarations after it reach through their statements and their bodies, in the order given.
Every module is imported and every name is a full name of a declaration. -/
elab "#reached " modules:ident+ " from " roots:ident+ : command => do
  let environment ← getEnv
  let modules := modules.map (·.getId)
  let roots := roots.map (·.getId)
  for module in modules do
    unless (environment.getModuleIdx? module).isSome do throwError "no module {module}"
  for name in roots do
    unless environment.contains name do throwError "no declaration {name}"
  let some seen := reachFrom environment 10000000 roots.toList {}
    | throwError "the declarations reached are more than the fuel"
  let held := seen.toList.filterMap fun name =>
    (environment.getModuleIdxFor? name).bind fun index =>
      environment.header.moduleNames[index.toNat]?
  logInfo m!"{modules.filter held.contains}"
