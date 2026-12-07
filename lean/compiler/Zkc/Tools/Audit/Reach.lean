import Lean

/-!
# What a constant reaches

The walk that the audit's rules on axioms and on what the kernel evaluates share: from some
constants, by a step, every constant once, with who uses whom; and from a constant back to
everything that reaches it.
-/

set_option autoImplicit false

namespace Zkc.Tools.Audit

open Lean

/-- The constants that a constant uses directly, aligned with `Lean.Kernel.Environment.replay`
and `Lean.collectAxioms`. -/
def usedConstants (info : ConstantInfo) : NameSet :=
  let base := info.getUsedConstantsAsSet
  let base := match info with
    | .inductInfo value => value.all.foldl (fun (acc : NameSet) n => acc.insert n) base
    | _ => base
  base.erase info.name

/-- Every constant that the given ones reach by a step (by default, through everything that a
constant uses), each visited once: the axioms among them, and for each constant the constants
that use it. Walks every module copy of duplicate declarations so
a later module's clean proof cannot shadow an earlier module's forbidden axiom. -/
def dependencies (env : Environment) (starts : Array Name)
    (step : ConstantInfo → NameSet := usedConstants) :
    Array Name × Std.HashMap Name (Array Name) × Nat := Id.run do
  let mut duplicated : Std.HashSet Name := {}
  for (data, modIdx) in env.header.moduleData.zipIdx do
    for name in data.constNames do
      if (env.getModuleIdxFor? name).map (·.toNat) != some modIdx then
        duplicated := duplicated.insert name
  let mut dupInfos : Std.HashMap Name (Array ConstantInfo) := {}
  unless duplicated.isEmpty do
    for data in env.header.moduleData do
      for name in data.constNames, info in data.constants do
        if duplicated.contains name then
          dupInfos := dupInfos.alter name fun
            | some prev => some (prev.push info)
            | none => some #[info]
  let mut visited : Std.HashSet Name := {}
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut axioms : Array Name := #[]
  let mut axiomSet : Std.HashSet Name := {}
  let mut stack : Array Name := Array.mkEmpty starts.size
  for start in starts do
    unless visited.contains start do
      visited := visited.insert start
      stack := stack.push start
  while true do
    let some name := stack.back? | break
    stack := stack.pop
    let infos : Array ConstantInfo :=
      match dupInfos[name]? with
      | some arr => arr
      | none => match env.find? name with | some info => #[info] | none => #[]
    let mut seenUsed : Std.HashSet Name := {}
    for info in infos do
      if info matches .axiomInfo _ then
        unless axiomSet.contains name do
          axiomSet := axiomSet.insert name
          axioms := axioms.push name
      for used in step info do
        unless seenUsed.contains used do
          seenUsed := seenUsed.insert used
          users := users.alter used fun
            | some found => some (found.push name)
            | none => some #[name]
          unless visited.contains used do
            visited := visited.insert used
            stack := stack.push used
  return (axioms, users, visited.size)

/-- The constants that reach an axiom: the axiom itself and every constant that uses one that
reaches it. -/
def reaching (users : Std.HashMap Name (Array Name)) (axiom_ : Name) : Std.HashSet Name := Id.run do
  let mut found : Std.HashSet Name := ({} : Std.HashSet Name).insert axiom_
  let mut stack := #[axiom_]
  while true do
    let some name := stack.back? | break
    stack := stack.pop
    for user in users.getD name #[] do
      unless found.contains user do
        found := found.insert user
        stack := stack.push user
  return found

end Zkc.Tools.Audit
