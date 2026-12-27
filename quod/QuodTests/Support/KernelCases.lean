module

public import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Util.FindExpr

/-!
Two tactics for statements with variables that the kernel computes. `kernel_decides` proves one that
it decides whatever the variables are.

`kernel_cases` proves an equation of two computations that speak of what is not known: a value of a
variable, or what a variable interpretation gives a function. `kernel_rfl` closes an equation whose
two sides the kernel computes to one term. Here a side can stop at a value that decides how it goes
on, the outcome of a test or whether a function has a value, and then there is a proof for each
constructor of that value.

The tactics make a term, and the kernel checks it like any other. So a mistake here makes no false
theorem: it makes a proof that is refused, or none. And `kernel_cases` can fail at a true equation.
It has a proof for each constructor of a value, also for one that cannot be, as where a total
function gives nothing.

`kernel_cases` goes as follows. The kernel computes both sides. Where one stops at a value (`Stop`),
the proof goes on with each constructor of the value and with the equation that says so, and this
equation rewrites every place where a side stops at the same value again. Where both sides have a
constructor, each field is compared, and two functions are compared at a variable. All that is
asked of a term is asked of the kernel: the comparison of the elaborator is too slow on these terms.
-/

namespace QuodTests.KernelCases

open Lean Meta Elab Tactic

public meta section

/-! ## What the kernel answers -/

/-- What the kernel answers, in the context of the goal. -/
def kernel {α : Type} (ask : Lean.Environment → LocalContext → Except Kernel.Exception α) :
    MetaM α := do
  match ask (← getEnv) (← getLCtx) with
  | .ok answer => return answer
  | .error problem => throwError problem.toMessageData {}

/-- A term, computed until its head is a constructor or it stops. -/
def computed (term : Expr) : MetaM Expr := kernel (Kernel.whnf · · term)

/-- The type of a term, computed. -/
def typed (term : Expr) : MetaM Expr := do computed (← kernel (Kernel.check · · term))

/-- The level of a type. -/
def leveled (type : Expr) : MetaM Level := do
  let .sort level ← typed type | throwError "no type: {type}"
  return level

/-- Whether two terms compute to one. -/
def same (one other : Expr) : MetaM Bool := do
  try kernel (Kernel.isDefEq · · one other) catch _ => return false

/-- A variable of this type in what follows. No instance is looked for in it. -/
def withVariable {α : Type} (name : Name) (type : Expr) (next : Expr → MetaM α) : MetaM α := do
  let id ← mkFreshFVarId
  withLCtx ((← getLCtx).mkLocalDecl id name type) (← getLocalInstances) (next (.fvar id))

/-- Variables for the first arguments of a function of this type, as many as the number says. -/
def withVariables {α : Type} (number : Nat) (type : Expr) (next : Array Expr → MetaM α)
    (before : Array Expr := #[]) : MetaM α :=
  match number, type with
  | number + 1, .forallE name first rest _ => withVariable name first fun value =>
      withVariables number (rest.instantiate1 value) next (before.push value)
  | _, _ => next before

/-- The fuel of the recursions below: how deep they go at most. They follow what the kernel
computes, which gives them no measure. -/
def deepest : Nat := 1000000

/-! ## Where a computation stops -/

/-- A value that is not known, where it stands in a term. -/
structure Hole where
  value : Expr
  type : Expr
  level : Level

/-- That a value is the one in the hole. -/
def Hole.is (hole : Hole) (other : Expr) : Expr :=
  mkApp3 (.const ``Eq [hole.level]) hole.type hole.value other

/-- A proof about the value in the hole, for another value with a proof that it is the same. The
property is a function of the value and of that proof. -/
def Hole.carry (hole : Hole) (property fact other proof : Expr) : Expr :=
  mkAppN (.const ``Eq.rec [.zero, hole.level])
    #[hole.type, hole.value, property, fact, other, proof]

/-- A proof about the value in the hole, from one about another value. -/
def Hole.back (hole : Hole) (property fact other proof : Expr) : Expr :=
  let joined := mkAppN (.const ``Eq.trans [hole.level])
    #[hole.type, hole.value, other, .bvar 1, proof, .bvar 0]
  let there : Hole := { hole with value := other }
  there.carry (.lam `value hole.type
      (.lam `proof (there.is (.bvar 0)) (mkApp2 property (.bvar 1) joined).headBeta .default)
      .default)
    fact hole.value (mkAppN (.const ``Eq.symm [hole.level]) #[hole.type, hole.value, other, proof])

/-- A term whose type speaks of the value in the hole, for another value. The type is given over
the variables `value` and `proof`. A proof is carried over, and a function is one of what is
carried back. -/
def Hole.carried (hole : Hole) (value proof : Expr) :
    (fuel : Nat) → (type : Expr) → MetaM ((term other proof : Expr) → Expr)
  | 0, type => throwError "a function of too many arguments: {type}"
  | fuel + 1, type => do
    let speaks (type : Expr) := value.occurs type || proof.occurs type
    unless speaks type do return fun term _ _ => term
    if (← leveled type).isZero then return hole.carry (← mkLambdaFVars #[value, proof] type)
    let type ← computed type
    unless speaks type do return fun term _ _ => term
    let .forallE name first rest _ := type | throwError "neither a proof nor a function: {type}"
    withVariable name first fun given => do
      let next ← hole.carried value proof fuel (rest.instantiate1 given)
      let domain ← mkLambdaFVars #[value, proof] first
      let speaks := speaks first
      return fun term other proof =>
        let argument := if speaks then hole.back domain given other proof else given
        .lam name (mkApp2 domain other proof).headBeta
          ((next (mkApp term argument) other proof).abstract #[given]) .default

/-- What a recursor is given after the value that it goes by, where another value stands in the hole
of that value. -/
def Hole.besides (hole : Hole) (motive : Expr) (around : (other proof : Expr) → Expr)
    (arguments : Array Expr) : MetaM ((other proof : Expr) → Array Expr) := do
  withVariable `value hole.type fun value => do
    withVariable `proof (hole.is value) fun proof => do
      let mut type := (mkApp motive (around value proof)).headBeta
      let mut made := #[]
      for argument in arguments do
        let .forallE _ first rest _ ← computed type | throwError "no function: {type}"
        made := made.push ((← hole.carried value proof deepest first) argument)
        type := rest.instantiate1 argument
      return fun other proof => made.map (· other proof)

/-- A place where a computation stops at a value whose constructor decides how it goes on. -/
structure Stop where
  hole : Hole
  /-- The value, computed. -/
  value : Expr
  /-- The whole term with another value there, and with a proof that this is the value. -/
  around : (other proof : Expr) → Expr

/-- How far a term is computed. -/
inductive Reached where
  /-- Its head is a constructor, or it is a function. -/
  | done
  /-- It is a variable with projections and arguments, or it goes on by a natural or a list, which
  have constructors without end. -/
  | unknown
  | stop (place : Stop)

/-- How far a computed term came. The value by which a recursor goes on is asked in turn. -/
def reached : (fuel : Nat) → (term : Expr) → MetaM Reached
  | 0, term => throwError "a computation that waits for too many values: {term}"
  | fuel + 1, term => do
    let head := term.getAppFn
    let arguments := term.getAppArgs
    match head with
    | .const name _ =>
      let some (.recInfo info) := (← getEnv).find? name | return .done
      let place := info.getMajorIdx
      let some value := arguments[place]? | return .done
      let stop (inner : Stop) : MetaM Reached := do
        let beside ← inner.hole.besides arguments[info.numParams]! inner.around
          (arguments.extract (place + 1) arguments.size)
        let before := arguments.extract 0 place
        let around (other proof : Expr) : Expr :=
          mkAppN head (before.push (inner.around other proof) ++ beside other proof)
        return .stop { inner with around }
      let whole ← computed value
      match ← reached fuel whole with
      | .done => return .done
      | .stop inner => stop inner
      | .unknown =>
        let some (.inductInfo cases) := (← getEnv).find? info.getMajorInduct | return .unknown
        if cases.isRec then return .unknown
        let type ← typed value
        stop ⟨⟨value, type, ← leveled type⟩, whole, fun other _ => other⟩
    | .proj type index inner =>
      let .stop place ← reached fuel (← computed inner) | return .unknown
      let around (other proof : Expr) : Expr :=
        mkAppN (.proj type index (place.around other proof)) arguments
      return .stop { place with around }
    | .fvar _ => return .unknown
    | _ => return .done

/-! ## The proof -/

/-- A value whose constructor is known, with the proof of the equation. -/
structure Known where
  value : Expr
  is : Expr
  proof : Expr

/-- What is known of a value. -/
def known (facts : List Known) (value : Expr) : MetaM (Option Known) :=
  facts.findM? fun fact => same fact.value value

/-- The constructors at the head of a term, so many deep, for a message. -/
def heads : (depth : Nat) → (term : Expr) → MetaM MessageData
  | 0, _ => return m!"…"
  | depth + 1, term => do
    let term ← computed term
    let .const name _ := term.getAppFn | return m!"…"
    let some (.ctorInfo info) := (← getEnv).find? name | return m!"…"
    let fields ← (term.getAppArgs.extract info.numParams term.getAppNumArgs).mapM (heads depth)
    return fields.foldl (fun shown field => m!"{shown} ({field})") m!"{.ofConstName name}"

/-- What is said of two terms that are not equal. -/
def apart {α : Type} (left right : Expr) : MetaM α := do
  throwError "the two sides are {← heads 5 left} and {← heads 5 right}"

/-- A proof that two terms of a type are equal. -/
def equal : (fuel : Nat) → (type left right : Expr) → (facts : List Known) → MetaM Expr
  | 0, _, left, right, _ => apart left right
  | fuel + 1, type, left, right, facts => do
    let type ← computed type
    let level ← leveled type
    let equation (one other : Expr) : Expr := mkApp3 (.const ``Eq [level]) type one other
    -- Two functions are compared at a variable.
    if let .forallE name domain rest _ := type then
      let values ← withVariable name domain fun value => do
        let at_ (function : Expr) := (mkApp function value).headBeta
        mkLambdaFVars #[value]
          (← equal fuel (rest.instantiate1 value) (at_ left) (at_ right) facts)
      let results ← withVariable name domain fun value => leveled (rest.instantiate1 value)
      return mkAppN (.const ``funext [← leveled domain, results])
        #[domain, .lam name domain rest .default, left, right, values]
    let left ← computed left
    let right ← computed right
    -- A side that stops goes on with what is known of the value there, or with each constructor.
    let goOn (side : Expr) (place : Stop) (next : Expr → MetaM Expr)
        (join : (made proof rest : Expr) → Expr) : MetaM Expr := do
      let hole := place.hole
      match ← known facts place.value with
      | some fact =>
        let made := place.around fact.is fact.proof
        let property ← withVariable `value hole.type fun value => do
          withVariable `proof (hole.is value) fun proof =>
            mkLambdaFVars #[value, proof] (equation side (place.around value proof))
        let proof := hole.carry property (mkApp2 (.const ``Eq.refl [level]) type side) fact.is
          fact.proof
        return join made proof (← next made)
      | none =>
        let .const name levels := hole.type.getAppFn | throwError "no constructors: {hole.type}"
        let some (.inductInfo info) := (← getEnv).find? name
          | throwError "no constructors: {hole.type}"
        let parameters := hole.type.getAppArgs
        let motive ← withVariable `value hole.type fun value =>
          mkLambdaFVars #[value] (.forallE `is (hole.is value) (equation left right) .default)
        let branches ← info.ctors.toArray.mapM fun constructor => do
          let made := mkAppN (.const constructor levels) parameters
          let number := (← getConstInfoCtor constructor).numFields
          withVariables number (← kernel (Kernel.check · · made)) fun fields => do
            let made := mkAppN made fields
            withVariable `is (hole.is made) fun proof => do
              mkLambdaFVars (fields.push proof)
                (← equal fuel type left right (⟨place.value, made, proof⟩ :: facts))
        return mkApp
          (mkAppN (.const (name ++ `casesOn) (.zero :: levels))
            (parameters ++ #[motive, hole.value] ++ branches))
          (mkApp2 (.const ``Eq.refl [hole.level]) hole.type hole.value)
    -- Where a side stops, or is a whole value that is known.
    let stopped (side : Expr) : MetaM (Option Stop) := do
      match ← reached deepest side with
      | .stop place => return some place
      | .unknown =>
        let whole : Stop := ⟨⟨side, type, level⟩, side, fun other _ => other⟩
        return (← known facts side).map fun _ => whole
      | .done => return none
    if let some place ← stopped left then
      return ← goOn left place (equal fuel type · right facts) fun made proof rest =>
        mkAppN (.const ``Eq.trans [level]) #[type, left, made, right, proof, rest]
    if let some place ← stopped right then
      return ← goOn right place (equal fuel type left · facts) fun made proof rest =>
        mkAppN (.const ``Eq.trans [level]) #[type, left, made, right, rest,
          mkAppN (.const ``Eq.symm [level]) #[type, right, made, proof]]
    if ← same left right then return mkApp2 (.const ``Eq.refl [level]) type left
    -- Two terms with one constructor are equal field by field, from the first field on.
    let fields := left.getAppArgs
    let others := right.getAppArgs
    unless left.getAppFn == right.getAppFn && fields.size = others.size do apart left right
    for index in [0:fields.size] do
      unless ← same fields[index]! others[index]! do
        let field := fields[index]!
        let fieldType ← typed field
        let proof ← equal fuel fieldType field others[index]! facts
        let made := mkAppN left.getAppFn (fields.set! index others[index]!)
        let around := Expr.lam `field fieldType
          (mkAppN left.getAppFn (fields.set! index (.bvar 0))) .default
        let proof := mkAppN (.const ``congrArg [← leveled fieldType, level])
          #[fieldType, type, field, others[index]!, around, proof]
        return mkAppN (.const ``Eq.trans [level])
          #[type, left, made, right, proof, ← equal fuel type made right facts]
    apart left right

/-- Gives the main goal this proof of what it says. -/
def closed (proof : (statement : Expr) → MetaM Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    withLCtx (← instantiateLCtxMVars (← getLCtx)) (← getLocalInstances) do
      goal.assign (← proof (← instantiateMVars (← goal.getType)))
  replaceMainGoal []

/-- Closes an equation of two computations. The kernel computes both sides, and where one stops at a
value that is not known, there is a proof for each constructor of the value. -/
elab "kernel_cases" : tactic => closed fun statement => do
  let some (type, left, right) := statement.eq?
    | throwError "kernel_cases: the goal is no equation"
  equal deepest type left right []

/-- Proves a statement that the kernel decides. Variables may stand in it. -/
elab "kernel_decides" : tactic => closed fun statement => do
  let decidable ← synthInstance (mkApp (.const ``Decidable []) statement)
  let yes := Expr.const ``true []
  unless ← same (mkApp2 (.const ``Decidable.decide []) statement decidable) yes do
    throwError "kernel_decides: the kernel does not find that{indentExpr statement}"
  return mkApp3 (.const ``of_decide_eq_true []) statement decidable
    (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) yes)

end

end QuodTests.KernelCases
