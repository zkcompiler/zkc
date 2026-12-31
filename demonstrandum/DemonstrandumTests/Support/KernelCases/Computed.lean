module

public import Lean.Elab.Tactic.Basic
public import Quod.Datum.Ground
public import Std.Data.HashMap
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.CollectFVars
public meta import Lean.Meta.Tactic.Simp.Main
public meta import Std.Data.HashMap

/-!
What the kernel answers of a term, and equations of what it computes.

All that is asked of a term is asked of the kernel: the comparison of the elaborator is too slow on
the terms of a program.
-/

namespace DemonstrandumTests.KernelCases

open Lean Meta

public meta section

/-! ## What the kernel answers -/

/-- What the kernel has answered: what a term computes to, and whether two terms compute to one. And
what is found of numbers: how one is written in one way, and whether two are one, with the
proofs. -/
structure Answers where
  computed : Std.HashMap Expr Expr := {}
  same : Std.HashMap (Expr × Expr) Bool := {}
  plain : Std.HashMap Expr (Expr × Expr) := {}
  numbers : Std.HashMap (Expr × Expr) (Option Expr) := {}

/-- What is made with what the kernel computes. It is asked a thing once: a proof goes through a
program step by step, and a step begins with much of what the one before it had. -/
abbrev KernelM := StateRefT Answers MetaM

/-- Makes something where nothing is computed before. -/
def KernelM.make {α : Type} (make : KernelM α) : MetaM α := make.run' {}

/-- What the kernel answers, in the context of the goal. -/
def kernel {α : Type} (ask : Lean.Environment → LocalContext → Except Kernel.Exception α) :
    MetaM α := do
  match ask (← getEnv) (← getLCtx) with
  | .ok answer => return answer
  | .error problem => throwError problem.toMessageData {}

/-- A term, computed until its head is a constructor or it stops. -/
def computed (term : Expr) : KernelM Expr := do
  if let some made := (← get).computed[term]? then return made
  let made ← kernel (Kernel.whnf · · term)
  modify fun answers => { answers with computed := answers.computed.insert term made }
  return made

/-- Whether two terms compute to one. -/
def same (one other : Expr) : KernelM Bool := do
  if one == other then return true
  if let some answer := (← get).same[(one, other)]? then return answer
  let answer ← try kernel (Kernel.isDefEq · · one other) catch _ => pure false
  modify fun answers => { answers with same := answers.same.insert (one, other) answer }
  return answer

/-- The level of a type. -/
def leveled (type : Expr) : KernelM Level := do
  let .sort level ← computed (← inferType type) | throwError "no type: {type}"
  return level

/-- A variable of this type in what follows. No instance is looked for in it. -/
def withVariable {α : Type} (name : Name) (type : Expr) (next : Expr → KernelM α) : KernelM α := do
  let id ← mkFreshFVarId
  withLCtx ((← getLCtx).mkLocalDecl id name type) (← getLocalInstances) (next (.fvar id))

/-- Variables for the first arguments of a function of this type, as many as the number says. -/
def withVariables {α : Type} (number : Nat) (type : Expr) (next : Array Expr → KernelM α)
    (before : Array Expr := #[]) : KernelM α :=
  match number, type with
  | number + 1, .forallE name first rest _ => withVariable name first fun value =>
      withVariables number (rest.instantiate1 value) next (before.push value)
  | _, _ => next before

/-- The fuel of the recursions below: how deep they go at most. They follow what the kernel
computes, which gives them no measure. -/
def deepest : Nat := 1000000

/-- The constructor at the head of a computed term, with its parameters and its fields. -/
def constructor? (term : Expr) : KernelM (Option (ConstructorVal × Array Expr × Array Expr)) := do
  let .const name _ := term.getAppFn | return none
  let some (.ctorInfo info) := (← getEnv).find? name | return none
  let arguments := term.getAppArgs
  return some (info, arguments.extract 0 info.numParams,
    arguments.extract info.numParams arguments.size)

/-- A datum, computed all through. What was computed is kept, since a datum that a program gives
stands in each of its parts as that program. -/
def writtenOut : (fuel : Nat) → (term : Expr) → StateT (Std.HashMap Expr Expr) KernelM Expr
  | 0, term => return term
  | fuel + 1, term => do
    if let some made := (← get)[term]? then return made
    let mut made ← computed term
    if let some (_, parameters, fields) ← constructor? made then
      made := mkAppN made.getAppFn (parameters ++ (← fields.mapM (writtenOut fuel)))
    modify (·.insert term made)
    return made

/-- A proof as a function of the variables in it, applied to them. The function is a closed term. So
what puts something for a variable in a term goes past the proof, and the kernel checks it once,
wherever it stands. -/
def closedProof (statement proof : Expr) : MetaM Expr := do
  let used ← (collectFVars (collectFVars {} statement) proof).addDependencies
  let variables := (← sortFVarIds used.fvarIds).map .fvar
  let function := mkApp2 (.const ``id [.zero]) (← mkForallFVars variables statement)
    (← mkLambdaFVars variables proof)
  return mkAppN function variables

/-! ## Equations -/

/-- A type with its level. -/
structure Sorted where
  type : Expr
  level : Level

/-- A type, computed, with its level. -/
def sorted (type : Expr) : KernelM Sorted := do
  let type ← computed type
  return ⟨type, ← leveled type⟩

/-- That two terms are equal. -/
def Sorted.equation (sort : Sorted) (one other : Expr) : Expr :=
  mkApp3 (.const ``Eq [sort.level]) sort.type one other

/-- The equation of two terms that compute to one. -/
def Sorted.refl (sort : Sorted) (term : Expr) : Expr :=
  mkApp2 (.const ``Eq.refl [sort.level]) sort.type term

/-- An equation the other way round. -/
def Sorted.symm (sort : Sorted) (one other proof : Expr) : Expr :=
  mkAppN (.const ``Eq.symm [sort.level]) #[sort.type, one, other, proof]

/-- Two equations, one after the other. -/
def Sorted.trans (sort : Sorted) (one middle other first second : Expr) : Expr :=
  mkAppN (.const ``Eq.trans [sort.level]) #[sort.type, one, middle, other, first, second]

/-- The equation of what a function gives at two equal values of a type. -/
def Sorted.congr (sort : Sorted) (type one other around proof : Expr) : KernelM Expr := do
  return mkAppN (.const ``congrArg [← leveled type, sort.level])
    #[type, sort.type, one, other, around, proof]

/-- A step from one of some values to another that is equal. -/
structure Step where
  /-- Which of the values it is. -/
  index : Nat
  type : Expr
  one : Expr
  other : Expr
  proof : Expr
  /-- How the two stand among the values. -/
  put : Expr → Expr := id

/-- The values after some steps, with the proof that what stands around them is the same. -/
def Sorted.after (sort : Sorted) (around : Array Expr → Expr) (values : Array Expr)
    (steps : Array Step) : KernelM (Array Expr × Expr) := do
  let first := around values
  steps.foldlM (init := (values, sort.refl first)) fun (now, proof) step => do
    let there (value : Expr) : Array Expr := now.set! step.index (step.put value)
    let next := there step.other
    let function := Expr.lam `value step.type (around (there (.bvar 0))) .default
    let one ← sort.congr step.type step.one step.other function step.proof
    return (next, sort.trans first (around now) (around next) proof one)

/-- A proof of what is decided, where the kernel finds that it is so. -/
def decided? (statement decidable : Expr) : KernelM (Option Expr) := do
  let yes := Expr.const ``true []
  unless ← same (mkApp2 (.const ``Decidable.decide []) statement decidable) yes do return none
  return some (mkApp3 (.const ``of_decide_eq_true []) statement decidable
    (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) yes))

end

end DemonstrandumTests.KernelCases
