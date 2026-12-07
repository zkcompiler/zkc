import Zkc.Tools.Audit.Reach
import Zkc.Kernel.Evaluated

/-!
# What the kernel is made to evaluate

A proof by the kernel's decision, and an equation that the kernel finds by evaluation, hold
where the kernel can reduce the definitions that it meets. A definition that takes a classical
instance in one of its branches reduces on every input that does not take the branch: every
test passes, and the first input that takes it fails, at an author and not here. The rule:

> No definition of a library, among what a proof makes the kernel evaluate, reaches
> `Classical.choice` through definitions.

- **What a proof makes the kernel evaluate** is read from the proof: of each decision
  (`of_decide_eq_true`) the proposition and its instance; of each equation that the kernel
  finds by evaluation (`Zkc.Kernel.evaluated`, by which `kernel_rfl`, `kernel_ok` and
  `kernel_normal` state theirs) the two sides. No list of evaluated definitions is kept by
  hand. A reflexivity that is not so marked is no root: it is the proof of every equation
  lemma, also of a definition that nothing evaluates.
- **Through definitions**: from a definition to the constants of its value, and from an
  inductive type to its constructors. A theorem is not gone through, since a proof is not
  evaluated: a definition may hold a proof that uses a classical lemma, and `Quot.sound` in a
  proof is no finding. Nor is an opaque constant, which the kernel does not unfold.
- **Of a library** (`scope`): a definition of the tests or of another package is no finding. A
  fixture of a test is evaluated at the inputs that the test has, and the kernel accepted it; a
  definition of a library is evaluated at inputs that no test has. The definition that is
  reported is the one whose value leaves the library for what reaches the choice.

The walk is over terms and not over what a reduction takes, which is how it speaks of every
branch. It also goes into a proof that stands inside a definition's value instead of in a
theorem of its own; a definition is then reported that no evaluation takes to the choice, and
the remedy is to state that proof as a theorem.
-/

set_option autoImplicit false

namespace Zkc.Tools.Audit.Evaluated

open Lean

/-- What a term makes the kernel evaluate: the proposition and the instance of each decision,
and the two sides of each marked equation. Each subterm is visited once. -/
partial def rootsIn (e : Expr) : StateM (Std.HashSet Expr × Array Expr × Nat × Nat) Unit := do
  if (← get).1.contains e then return
  match e with
  | .app f a =>
    modify fun (seen, roots, decisions, equations) => (seen.insert e, roots, decisions, equations)
    -- at the proposition and the instance, whatever it is applied to after them: the proof of
    -- the decision, and more where the decided proposition takes arguments
    if e.isAppOfArity ``of_decide_eq_true 2 then
      modify fun (seen, roots, decisions, equations) =>
        (seen, (roots.push (e.getArg! 0)).push (e.getArg! 1), decisions + 1, equations)
    if e.isAppOfArity ``Zkc.Kernel.evaluated 4 then
      modify fun (seen, roots, decisions, equations) =>
        (seen, (roots.push (e.getArg! 1)).push (e.getArg! 2), decisions, equations + 1)
    rootsIn f
    rootsIn a
  | .lam _ t b _ | .forallE _ t b _ =>
    modify fun (seen, roots, decisions, equations) => (seen.insert e, roots, decisions, equations)
    rootsIn t
    rootsIn b
  | .letE _ t v b _ =>
    modify fun (seen, roots, decisions, equations) => (seen.insert e, roots, decisions, equations)
    rootsIn t
    rootsIn v
    rootsIn b
  | .mdata _ b | .proj _ _ b => rootsIn b
  | _ => return

/-- The step of an evaluation: from a definition to the constants of its value, from an
inductive type to its constructors, and from nothing else. -/
def step (info : ConstantInfo) : NameSet :=
  match info with
  | .defnInfo value => value.value.getUsedConstantsAsSet
  | .inductInfo value => value.ctors.foldl (fun (acc : NameSet) n => acc.insert n) {}
  | _ => {}

/-- A definition of a library that the kernel is made to evaluate and that reaches the choice
through definitions. -/
structure Found where
  /-- The definition whose value leaves the library for what reaches the choice. -/
  definition : Name
  /-- A constant whose proof makes the kernel evaluate it. -/
  holder : Name
  /-- From the definition to the choice, through definitions. -/
  path : List Name

/-- What the rule read and what it found. -/
structure Result where
  decisions : Nat := 0
  equations : Nat := 0
  /-- The constants that the roots reach through definitions. -/
  reached : Std.HashSet Name := {}
  found : Array Found := #[]

/-- The line of a finding. -/
def Found.line (found : Found) : String :=
  s!"{found.definition}: a proof makes the kernel evaluate it ({found.holder}), and it reaches " ++
    s!"{``Classical.choice} through definitions: {" → ".intercalate (found.path.map toString)}"

/-- **The rule, on the proofs of some constants**: `holders` are the constants whose proofs are
read (each copy of a declaration that two modules hold), and `scope` says which modules are of
a library. -/
def check (env : Environment) (holders : Array ConstantInfo) (scope : Name → Bool) : Result :=
  Id.run do
  let mut decisions := 0
  let mut equations := 0
  -- a root's constant, with the first holder whose proof names it
  let mut holderOf : Std.HashMap Name Name := {}
  let mut starts : Array Name := #[]
  for info in holders do
    let some value := info.value? (allowOpaque := true) | continue
    let used := value.getUsedConstantsAsSet
    unless used.contains ``of_decide_eq_true || used.contains ``Zkc.Kernel.evaluated do continue
    let (_, roots, d, e) := ((rootsIn value).run ({}, #[], 0, 0)).2
    decisions := decisions + d
    equations := equations + e
    for root in roots do
      for name in root.getUsedConstants do
        unless holderOf.contains name do
          holderOf := holderOf.insert name info.name
          starts := starts.push name
  let (_, users, _) := dependencies env starts step
  let reached : Std.HashSet Name := users.fold (init := starts.foldl (·.insert ·) {})
    fun acc used _ => acc.insert used
  let tainted := reaching users ``Classical.choice
  let inLibrary (name : Name) : Bool :=
    ((env.getModuleIdxFor? name).bind fun index => env.header.moduleNames[index.toNat]?).any scope
  let mut found : Array Found := #[]
  for name in tainted.toArray.qsort (·.toString < ·.toString) do
    unless inLibrary name do continue
    let some info := env.find? name | continue
    -- reported where its value leaves the library for what reaches the choice
    let some next := (step info).toList.find? fun used => tainted.contains used && !inLibrary used
      | continue
    let mut path := [next, name]
    let mut at_ := next
    for _ in [0:64] do
      if at_ == ``Classical.choice then break
      let some info := env.find? at_ | break
      let some further := (step info).toList.find? tainted.contains | break
      path := further :: path
      at_ := further
    -- a root that reaches it, for the proof to look at
    let above := reaching users name
    let holder := (starts.find? above.contains).bind (holderOf[·]?)
    found := found.push { definition := name, holder := holder.getD name, path := path.reverse }
  return { decisions, equations, reached, found }

end Zkc.Tools.Audit.Evaluated
