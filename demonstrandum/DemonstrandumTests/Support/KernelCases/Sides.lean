module

public import DemonstrandumTests.Support.KernelCases.Forms
public import DemonstrandumTests.Support.KernelCases.Stops
public meta import DemonstrandumTests.Support.KernelCases.Forms
public meta import DemonstrandumTests.Support.KernelCases.Stops
public meta import Lean.Util.FindExpr

/-!
Where the two sides of an equation stand while it is proved, what is known there (`Context'`), and
how a side goes on at a value (`goOn`).
-/

namespace DemonstrandumTests.KernelCases

open Lean Meta

public meta section

/-! ## What is known -/

/-- A value whose constructor is known, with the proof of the equation. -/
structure Known where
  value : Expr
  is : Expr
  proof : Expr

/-- The variable at the head of a value that is not known, and how the value is had from it. Two
values that are the same have the same. -/
def trail : (value : Expr) → (path : List (Option Nat)) → Option FVarId × List (Option Nat)
  | .proj _ index inner, path => trail inner (some index :: path)
  | .app function _, path => trail function (none :: path)
  | .fvar id, path => (id, path)
  | _, path => (none, path)

/-- What is known of a value. -/
def known (facts : List Known) (value : Expr) : KernelM (Option Known) :=
  facts.findM? fun fact => do
    if trail fact.value [] == trail value [] then same fact.value value else return false

/-- What the value in a hole is by what is known, with the proof. A test of naturals can be known
where the numbers are written in another way, so it is looked for with each written in one way
too. -/
def knownAt (facts : List Known) (hole : Hole) : KernelM (Option (Expr × Expr)) := do
  if let some fact ← known facts hole.value then return some (fact.is, fact.proof)
  let some (test, alike) ← hole.written?.bindM testInOneWay? | return none
  if (← constructor? test).isSome then return some (test, alike)
  let some fact ← known facts test | return none
  let sort : Sorted := ⟨hole.type, hole.level⟩
  return some (fact.is, sort.trans hole.value test fact.is alike fact.proof)

/-! ## Where the two sides stand -/

/-- A side of an equation, and where its computation stands. -/
structure Side extends Stand where
  whole : Expr

/-- A side of which nothing is computed. -/
def Side.of (term : Expr) : Side := { whole := term, term }

/-- How far the computation of a side came. Laws can have made it another side, with the proof that
the two are the same. -/
structure Come where
  reached : Reached
  side : Side
  proof? : Option Expr

/-- How far a side came, from how far its computation came and where that stands. A side that is not
known is given as it is written. -/
def Side.come (side : Side) : Reached × Stand → KernelM Come := fun (reached, stand) => do
  let (whole, layers, proof?) ← stand.whole
  match reached with
  | .done => return { reached, side := .of whole, proof? }
  | .unknown _ =>
    let whole := if stand.layers.any (·.isProcess) then whole else
      (stand.change?.map (·.now)).getD side.whole
    return { reached, side := .of whole, proof? }
  | _ => return { reached, side := { whole, layers, term := stand.term }, proof? }

/-- The proof that the left side is the right one, from a proof with what laws made of a side. -/
def Come.back (come : Come) (sort : Sorted) (left right : Expr) (isLeft : Bool) (rest : Expr) :
    Expr :=
  match come.proof? with
  | none => rest
  | some proof =>
    let made := come.side.whole
    if isLeft then sort.trans left made right proof rest
    else sort.trans left made right rest (sort.symm right made proof)

/-- The end of a round in the proof for two loops: `next` and `next'` are variables for what follows
the round of each, and `agree` is a variable that they agree at two forms of the same values. The
forms of the items are taken from the first end that is met: the type of the values in them, and
each form as a function of the round and of the values, and so are the types. -/
structure Ending where
  /-- Whether a value in an item that the round alone gives is known outside of it. -/
  stays : Bool
  round : Expr
  next : Expr
  next' : Expr
  agree : Expr
  /-- A variable for the rounds that are done, in the types of the values of the two states. -/
  done : Expr
  state : Form
  state' : Form
  /-- The types of the datum at which the two states stand, where they do. -/
  type? : Option Expr
  type'? : Option Expr
  items : IO.Ref (Option (Expr × Expr × Expr))

/-- What stands in one place at the end of a round for a value of each side. -/
structure Met where
  place : Place
  /-- What is given for the place on both sides. -/
  given : Expr
  /-- The steps of each side from its value to what stands there. -/
  steps : Array Step
  steps' : Array Step

/-- Whether what stands for a value in an item is given by the round with what is known outside of
the loop. Then it is known after the loop too. -/
def Ending.isKnown (ending : Ending) (value : Expr) : KernelM Bool := do
  unless ending.stays && value.hasFVar do return false
  let last := (← ending.round.fvarId!.getDecl).index
  (collectFVars {} value).fvarIds.allM fun id => return (← id.getDecl).index ≤ last

/-- What is known at a place of the proof. -/
structure Context' where
  statics : Statics := {}
  facts : List Known := []
  ends : List Ending := []
  sames : Array Same := #[]
  /-- Why the call at which the left side stands is not one that the right side stood at. -/
  problem? : Option Exception := none

/-- Goes on with a term in which a variable stands for each part that has sizes (`withStatics`), and
with what is given of functions that are called in it. -/
def withGiven {α : Type} (term : Expr) (next : Expr → Context' → KernelM α) : KernelM α := do
  let sames ← samesGiven
  withStatics {} term fun term statics => next term { statics, sames }

/-- A computed term that is a name of the datum: the text of it, where it has one. -/
def named? (term : Expr) : KernelM (Option String) := do
  let (``Quod.Datum.Key.mk, #[code]) := term.getAppFnArgs | return none
  return (← computed code).rawNatLit?.bind fun code => (Quod.Datum.Key.mk code).name?

/-- The constructors at the head of a term, so many deep, for a message. A name of the datum, a
number and a short term that has no constructor are shown as they are. -/
def heads : (depth : Nat) → (term : Expr) → KernelM MessageData
  | 0, _ => return m!"…"
  | depth + 1, term => do
    let term ← computed term
    if let some name ← named? term then return m!"`{name}`"
    if let some number := term.rawNatLit? then return m!"{number}"
    let some (info, _, fields) ← constructor? term |
      return if term.approxDepth < 8 then m!"{term}" else m!"…"
    let fields ← fields.mapM (heads depth)
    return fields.foldl (fun shown field => m!"{shown} ({field})") m!"{.ofConstName info.name}"

/-- What is said of two terms that are not found to be equal. -/
def apart {α : Type} (left right : Expr) : KernelM α := do
  throwError "the two sides are {← heads 5 left} and {← heads 5 right}"

/-- What is said where one side alone stands at a call. -/
def Context'.apart {α : Type} (context : Context') (left right : Expr) : KernelM α := do
  if let some problem := context.problem? then throw problem
  KernelCases.apart left right

/-- Goes into a call: goes on with what the call is, where it is given what its function is. -/
def Context'.into? (context : Context') (term : Expr) (next : Law → Context' → KernelM Expr) :
    KernelM (Option Expr) := do
  let (numbers, values, call) ← callOf term
  let some called := context.sames.find? (·.other == call.getAppFn) | return none
  let some (whole, isWhole) := called.whole? | return none
  let type ← inferType called.other
  let around := .lam `function type (mkApp2 (.bvar 0) numbers values) .default
  let sort ← sorted (← inferType call)
  withStatics context.statics whole fun whole statics => do
    let law := (whole.beta #[numbers, values], ← sort.congr type called.other whole around isWhole)
    return some (statics.back (← next law { context with statics }))

/-- Goes no further, since a computation goes on by the position that this variable stands for. The
message has the variable as its tag. -/
def waits {α : Type} (position : FVarId) : KernelM α :=
  throwError .tagged position.name
    m!"a computation goes on by the position {Expr.fvar position} in a sequence"

/-- Makes something, or gives the reason why it is not made. A computation that `waits` for a
position goes no further here either. -/
def attempt {α : Type} (make : KernelM α) : KernelM (Except Exception α) := do
  try return .ok (← make) catch problem =>
    let given ← getLCtx
    if problem.toMessageData.hasTag fun tag => given.contains ⟨tag⟩ then throw problem
    return .error problem

/-- A proof of a statement at every value of a type. Where a computation goes on by the position in
a sequence of a known length, the positions are taken one by one. -/
def atEvery (name : Name) (type : Expr) (statement : Expr → Expr)
    (prove : (value : Expr) → KernelM Expr) : KernelM Expr :=
  withVariable name type fun value => do
    try mkLambdaFVars #[value] (← prove value) catch problem =>
      unless problem.toMessageData.hasTag (· == value.fvarId!.name) do throw problem
      let some count ← positions? type | throw problem
      unless count ≤ mostItems do throw problem
      atEach count statement prove

/-- The largest number that the kernel is to compute from a term in which a variable stands. It
counts up to such a number. -/
def mostCounted : Nat := 1024

/-- Whether two fields compute to one. That is not asked of functions, which are compared at a
variable, nor of data with a variable, but for one number that is known and not large. A number can
be known where the kernel stops, as `n - n` is. -/
def sameAtOnce (type one other : Expr) : KernelM Bool := do
  let type ← computed type
  if type.isForall then return false
  if isData type && (one.hasFVar || other.hasFVar) then
    unless type.isConstOf ``Nat do return false
    let some number := (← plain one).1.rawNatLit? | return false
    unless number ≤ mostCounted && (← plain other).1.rawNatLit? = some number do return false
  same one other

/-- A side that stands at the value in the hole, with another value in its place: as a function of
that value and of the proof that it is the same, the side after that and the proof that it is this
side. -/
def Side.along (sort : Sorted) (side : Side) (hole : Hole) :
    KernelM ((is proof : Expr) → Side × Expr) := do
  let layers := side.layers
  -- Mostly no type speaks of the value. Then the layers stay as they are.
  if layers.all (·.isFree) then return fun is this =>
    let (whole, layers) := filled layers is
    ({ whole, toStand := .within layers is }, hole.within side.layers sort (is, this))
  withVariable `value hole.type fun value => withVariable `proof (hole.is value) fun proof => do
    let mut inner := value
    let mut layers' := #[]
    for layer in layers do
      let layer ← layer.carried hole value proof inner
      layers' := layers'.push layer
      inner := layer.fill inner
    let whole := inner
    let property ← mkLambdaFVars #[value, proof] (sort.equation side.whole whole)
    return fun is this =>
      let made := whole.replaceFVars #[value, proof] #[is, this]
      let layers := layers'.toList.map (·.replace #[value, proof] #[is, this])
      ({ whole := made, toStand := .within layers is },
        hole.carry property (sort.refl side.whole) is this)

/-- **A side goes on at a value**, by its law, by what is known of it, or with each of its
constructors. `next` proves the statement with what the side becomes in its place, and `join` puts
the proof that the side is that before it. -/
def goOn (sort : Sorted) (statement : Expr) (side : Side) (hole : Hole) (law? : Option Law)
    (context : Context') (next : Side → Context' → KernelM Expr)
    (join : (made proof rest : Expr) → Expr) : KernelM Expr := do
  let along ← side.along sort hole
  let onward (is this : Expr) (context : Context') : KernelM Expr := do
    let (after, proof) := along is this
    return join after.whole proof (← next after context)
  if let some (is, proof) := law? then return ← onward is proof context
  if let some (is, proof) ← knownAt context.facts hole then return ← onward is proof context
  let test? ← hole.written?.bindM testInOneWay?
  let .const name levels := hole.type.getAppFn | throwError "no constructors: {hole.type}"
  let some (.inductInfo info) := (← getEnv).find? name
    | throwError "no constructors: {hole.type}"
  let parameters := hole.type.getAppArgs
  let motive := .lam `value hole.type (.forallE `is (hole.is (.bvar 0)) statement .default) .default
  let branches ← info.ctors.toArray.mapM fun constructor => do
    let made := mkAppN (.const constructor levels) parameters
    withVariables (← getConstInfoCtor constructor).numFields (← inferType made) fun fields => do
      let made := mkAppN made fields
      withVariable `is (hole.is made) fun proof => do
        let test := test?.toList.map fun (test, alike) =>
          let sort : Sorted := ⟨hole.type, hole.level⟩
          let back := sort.symm hole.value test alike
          { value := test, is := made, proof := sort.trans test hole.value made back proof }
        let facts := ⟨hole.value, made, proof⟩ :: test ++ context.facts
        let context := { context with facts }
        mkLambdaFVars (fields.push proof) (← onward made proof context)
  return mkApp
    (mkAppN (.const (name ++ `casesOn) (.zero :: levels))
      (parameters ++ #[motive, hole.value] ++ branches))
    (mkApp2 (.const ``Eq.refl [hole.level]) hole.type hole.value)

/-- The arguments of a loop: the type of its state and that of its items, its number of rounds, what
a round does, and the first state. -/
structure Loop where
  state : Expr
  item : Expr
  count : Expr
  round : Expr
  start : Expr

/-- What a loop is made of. -/
def loopOf (loop : Expr) : KernelM Loop := do
  let #[_, _, state, count, items, round, start] := loop.getAppArgs | throwError "no loop: {loop}"
  let .lam _ _ item _ := items | throwError "the types of the items of a loop are {items}"
  if item.hasLooseBVars then throwError "the items of a loop have several types: {items}"
  return ⟨state, item, count, round, start⟩

/-- What the process of a loop is of: a vocabulary and an interpretation of it. -/
def processOf (loop : Expr) : KernelM (Array Expr) := do
  let monad := loop.getArg! 0
  let some process := monad.find? fun term =>
      [``Demonstrandum.Process, ``Demonstrandum.signature].any (term.isAppOfArity · 2)
    | throwError "the loop is no process: {monad}"
  return process.getAppArgs

/-- The pairs of a name of the datum and a value in a list, each with the number of the name. -/
def pairsOf? : (fuel : Nat) → (list : Expr) → KernelM (Option (Array (Nat × Expr)))
  | 0, _ => return none
  | fuel + 1, list => do
    match (← computed list).getAppFnArgs with
    | (``List.nil, _) => return some #[]
    | (``List.cons, #[_, first, rest]) =>
      let (``Prod.mk, #[_, _, name, value]) := (← computed first).getAppFnArgs | return none
      let (``Quod.Datum.Key.mk, #[code]) := (← computed name).getAppFnArgs | return none
      return (← pairsOf? fuel rest).map (#[(← numeral code, value)] ++ ·)
    | _ => return none

/-- What the rounds of a loop in a text pass on: of each name in its first state the value, and the
type that the text gives it before a round (`Demonstrandum.Text.Names.round`), over a variable for
the rounds that are done. -/
def typedNames? (prover : Prover) (loop : Loop) (done : Expr) :
    KernelM (Option (Array (Expr × Expr))) := do
  let some there := loop.round.find? fun part =>
      part.isAppOfArity ``Demonstrandum.Text.Names.round 6 && !part.appFn!.hasLooseBVars
    | return none
  let (``some, #[_, names]) := (← computed (.app there.appFn! done)).getAppFnArgs | return none
  let known := mkAppN (.const ``Demonstrandum.Text.Names.known [])
    ((there.getAppArgs.extract 0 2).push names)
  let some known ← pairsOf? deepest known | return none
  let some state ← pairsOf? deepest loop.start | return none
  let typed ← state.mapM fun (name, value) => do
    let some (_, known) := known.find? (·.1 = name) | return none
    let type := .app (.const ``Demonstrandum.Text.Known.type []) known
    return some (value, (← (plainly prover.value deepest type).run false).1)
  return typed.mapM id

/-- How many parts a value of the datum has, or a type of the datum, where it is a tuple. -/
def partsOf? (term : Expr) : KernelM (Option Nat) := do
  let parts? := match (← computed term).getAppFnArgs with
    | (``Demonstrandum.Val.tuple, #[_, parts]) => some parts
    | (``Quod.Datum.GroundTy.tuple, #[parts]) => some parts
    | _ => none
  let some parts := parts? | return none
  let mut rest ← computed parts
  let mut number := 0
  while rest.isAppOfArity ``List.cons 3 do
    rest ← computed rest.appArg!
    number := number + 1
  return some number

/-- The process around a loop, as a function of what stands in its place. -/
def Side.around (side : Side) : KernelM Expr := do
  return .lam `process (← inferType side.term)
    (side.layers.foldl (fun value layer => layer.fill value) (.bvar 0)) .default

/-- The proof that what stands around a process leaves its nodes in front, by computation. -/
def inFront (sort : Sorted) (statement : Expr) : KernelM Expr := do
  let .forallE _ node (.forallE _ next equation _) _ := statement
    | throwError "the law of what stands around a process: {statement}"
  return .lam `node node (.lam `next next (sort.refl equation.appFn!.appArg!) .default) .default

end

end DemonstrandumTests.KernelCases
