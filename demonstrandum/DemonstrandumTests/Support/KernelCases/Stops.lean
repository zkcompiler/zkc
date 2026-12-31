module

public import Demonstrandum.Semantics.Loops
public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Support.KernelCases.Calls
public import DemonstrandumTests.Support.KernelCases.Numbers
public import Quod.Datum.Def
public import Quod.Datum.Ground
public meta import DemonstrandumTests.Support.KernelCases.Numbers
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Util.ForEachExpr

/-!
How far the kernel computes a term in which variables stand, and what it waits for there
(`reached`).

A computation stops at a value whose constructor is not known, in the innermost of what goes on with
it (`Layer`). So it goes on from there with another value in that place, and nothing before it is
computed again (`Stand`). Some of what is met has a law, which says what it is.

What goes on after a process is not computed: it stays as it is written, and has a law for a process
that gives a value and one for a process that asks. The kernel itself would go past it to a recursor
over all that the process does. What it then has it is slow to compare, and it is so again for each
process around that one.

A law is one of what stands in its place, and laws follow one another there (`Change`). What is
around that place has the proof only once, where the computation stops for good.
-/

namespace DemonstrandumTests.KernelCases

open Lean Meta

public section

/-- What there is at the first position and at each one after it is there at every position. -/
@[expose] def atFirstAndAfter.{u} {count : Nat} {there : Fin (count + 1) → Sort u}
    (first : there ⟨0, Nat.zero_lt_succ count⟩)
    (after : (position : Fin count) → there (Fin.succ position)) :
    (position : Fin (count + 1)) → there position :=
  Fin.cases first after

/-- Where there is no position, anything is there at each. -/
@[expose] def atNone.{u} {there : Fin 0 → Sort u} (position : Fin 0) : there position :=
  position.elim0

/-- A test of two numbers is that of the same numbers written in another way. -/
theorem tested_alike (test : Nat → Nat → Bool) {x x' y y' : Nat} (one : x = x') (other : y = y') :
    test x y = test x' y' := by rw [one, other]

/-- A test that is true of a number and itself is true of two ways to write one number. -/
theorem tested_itself (test : Nat → Nat → Bool) (itself : ∀ number, test number number = true)
    {x y number : Nat} (one : x = number) (other : y = number) : test x y = true := by
  rw [one, other, itself]

/-- A value that is carried over an equation is that value, at another type. -/
theorem carried_same.{u, v} {α : Sort u} {one other : α} {there : (x : α) → one = x → Sort v}
    (value : there one rfl) (equation : one = other) :
    HEq (Eq.rec (motive := there) value equation) value := by
  subst equation
  exact HEq.rfl

/-- Items at positions that are the same up to the way in which their number is written are the same
at each position. -/
theorem items_alike {α : Type} {count count' : Nat} (same : count' = count)
    {items : Fin count → α} {items' : Fin count' → α} (alike : HEq items' items)
    (position : Fin count') : items' position = items (position.cast same) := by
  subst same
  cases alike
  rfl

end

public meta section

/-! ## A value that is not known -/

/-- A value that is not known, where it stands in a term. -/
structure Hole where
  value : Expr
  type : Expr
  level : Level
  /-- The value as it is written before it is computed, where a natural decides it. -/
  written? : Option Expr := none

/-- This term as a hole. Its type is computed, since its constructors are asked for. -/
def holeOf (value : Expr) : KernelM Hole := do
  let ⟨type, level⟩ ← sorted (← inferType value)
  return { value, type, level }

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

/-- A term whose type speaks of the value in the hole, for the variable `value` with the variable
`proof` that this is the value. The type is given over the two. A proof is carried over, and a
function is one of what is carried back. -/
def Hole.carried (hole : Hole) (value proof : Expr) :
    (fuel : Nat) → (type term : Expr) → KernelM Expr
  | 0, type, _ => throwError "a function of too many arguments: {type}"
  | fuel + 1, type, term => do
    let speaks (type : Expr) := value.occurs type || proof.occurs type
    unless speaks type do return term
    if (← leveled type).isZero then
      return hole.carry (← mkLambdaFVars #[value, proof] type) term value proof
    let type ← computed type
    unless speaks type do return term
    let .forallE name first rest _ := type | throwError "neither a proof nor a function: {type}"
    withVariable name first fun given => do
      let argument ← if speaks first then
          pure (hole.back (← mkLambdaFVars #[value, proof] first) given value proof)
        else pure given
      mkLambdaFVars #[given]
        (← hole.carried value proof fuel (rest.instantiate1 given) (mkApp term argument))

/-! ## What waits for a value -/

/-- What a term is by a law, and the proof. -/
abbrev Law := Expr × Expr

/-- What laws made of a term, with the proof that the two are the same. -/
structure Change where
  was : Expr
  now : Expr
  proof : Expr

/-- What a term became, where there was a change, and then by one more proof that what stands there
is another term. -/
def Change.andThen (change? : Option Change) (sort : Sorted) (here now proof : Expr) : Change :=
  match change? with
  | none => { was := here, now, proof }
  | some change => { change with now, proof := sort.trans change.was here now change.proof proof }

/-- What goes on with a value as soon as its constructor is known. The value stands in it as it is
written before it is computed. -/
inductive Layer where
  /-- A recursor with its arguments. It goes by the value of one of them. -/
  | recursor (head : Expr) (info : RecursorVal) (arguments : Array Expr)
  /-- A projection of a value, with what it is applied to. -/
  | projection (type : Name) (index : Nat) (value : Expr) (arguments : Array Expr)
  /-- A function that goes on after a process, with its arguments. The process is the one at this
  place. Laws can have made this of what stood there. -/
  | process (head : Expr) (place : Nat) (arguments : Array Expr) (change? : Option Change)

/-- The value for which a layer waits, as it is written. -/
def Layer.value : Layer → Expr
  | .recursor _ info arguments => arguments[info.getMajorIdx]!
  | .projection _ _ value _ => value
  | .process _ place arguments _ => arguments[place]!

/-- The layer with another value in it. -/
def Layer.at : Layer → (value : Expr) → Layer
  | .recursor head info arguments, value =>
    .recursor head info (arguments.set! info.getMajorIdx value)
  | .projection type index _ arguments, value => .projection type index value arguments
  | .process head place arguments _, value =>
    .process head place (arguments.set! place value) none

/-- The term that a layer is with this value in it. -/
def Layer.fill (layer : Layer) (value : Expr) : Expr :=
  match layer.at value with
  | .recursor head _ arguments => mkAppN head arguments
  | .projection type index value arguments => mkAppN (.proj type index value) arguments
  | .process head _ arguments _ => mkAppN head arguments

/-- The layer with other terms in the place of variables. -/
def Layer.replace (layer : Layer) (unknowns terms : Array Expr) : Layer :=
  let replaced (term : Expr) : Expr := term.replaceFVars unknowns terms
  match layer with
  | .recursor head info arguments => .recursor head info (arguments.map replaced)
  | .projection type index value arguments =>
    .projection type index (replaced value) (arguments.map replaced)
  | .process head place arguments _ => .process head place (arguments.map replaced) none

/-- The layer for the variable `value` in the hole, with the variable `proof` that this is the
value. `inner` is what stands in the layer then. What a recursor is given after `inner` can have a
type that speaks of it. -/
def Layer.carried (hole : Hole) (value proof inner : Expr) (layer : Layer) : KernelM Layer := do
  let .recursor head info arguments := layer.at inner | return layer.at inner
  let place := info.getMajorIdx
  if arguments.size ≤ place + 1 then return .recursor head info arguments
  let motive := mkAppN arguments[info.numParams]!
    (arguments.extract (place - info.numIndices) place)
  let mut type := (mkApp motive inner).headBeta
  let mut arguments := arguments
  for index in [place + 1:arguments.size] do
    let .forallE _ first rest _ ← computed type | throwError "no function: {type}"
    let argument := arguments[index]!
    arguments := arguments.set! index (← hole.carried value proof deepest first argument)
    type := rest.instantiate1 argument
  return .recursor head info arguments

/-- Whether nothing in a layer has a type that speaks of the value in it: a recursor is given
nothing after it, or gives one type at every value. -/
def Layer.isFree : Layer → Bool
  | .recursor _ info arguments =>
    let indices := info.numIndices + 1
    arguments.size ≤ info.getMajorIdx + 1 ||
      let motive := arguments[info.numParams]!
      motive.getNumHeadLambdas ≥ indices &&
        !(indices.repeat (·.bindingBody!) motive).hasLooseBVar 0
  | .projection .. | .process .. => true

/-- Whether a layer goes on by a type whose values have constructors without end, as a natural and a
list have. -/
def Layer.isEndless : Layer → KernelM Bool
  | .recursor _ info _ => do
    let some (.inductInfo cases) := (← getEnv).find? info.getMajorInduct | return true
    return cases.isRec
  | .projection .. | .process .. => return true

/-- Whether a layer goes on after a process. -/
def Layer.isProcess : Layer → Bool
  | .process .. => true
  | _ => false

/-- The type of the process after which a layer goes on. It asks what the layer asks, so its type is
read off that of the layer, and not off the process. -/
def Layer.typeOfProcess : Layer → KernelM Sorted
  | .process head _ arguments _ => do
    return ⟨.app (← inferType (mkAppN head arguments)).appFn! arguments[1]!, .succ .zero⟩
  | _ => throwError "no process stands in this layer"

/-- Whether a layer goes on by a natural. -/
def Layer.isByNatural : Layer → Bool
  | .recursor _ info _ => info.getMajorInduct == ``Nat
  | .projection .. | .process .. => false

/-- The functions that go on after a process, each with the number of its arguments and the place of
the process among them, and with its laws where the process gives a value and where it asks. -/
def afterProcess : List (Name × Nat × Nat × Name × Name) :=
  [(``PFunctor.FreeM.bind, 5, 3, ``Demonstrandum.bind_of_value, ``Demonstrandum.bind_of_question),
    (``PFunctor.FreeM.map, 5, 4, ``Demonstrandum.map_of_value, ``Demonstrandum.map_of_question)]

/-- The layer that a term is, where it goes on after a process. -/
def processLayer? (term : Expr) (change? : Option Change) : Option Layer := do
  let .const name _ := term.getAppFn | none
  let (_, number, place, _) ← afterProcess.find? (·.1 = name)
  guard (term.getAppNumArgs = number)
  return .process term.getAppFn place term.getAppArgs change?

/-! ## Where a computation stands -/

/-- What some layers are, one around the other, with a term in the innermost of them, and each layer
with what then stands in it. -/
def filled (layers : List Layer) (term : Expr) : Expr × List Layer :=
  let (whole, layers) := layers.foldl (init := (term, #[])) fun (term, layers) layer =>
    (layer.fill term, layers.push (layer.at term))
  (whole, layers.toList)

/-- The proof that some layers around the value in a hole are what they are around the value that a
law gives. No type in them is to speak of the value. -/
def Hole.within (hole : Hole) (layers : List Layer) (sort : Sorted) (law : Law) : Expr :=
  if layers.isEmpty then law.2 else
    mkAppN (.const ``congrArg [hole.level, sort.level])
      #[hole.type, sort.type, hole.value, law.1,
        .lam `value hole.type (filled layers (.bvar 0)).1 .default, law.2]

/-- Where a computation stands: at a term, in the innermost of some layers. The place of its laws is
in the first layer that goes on after a process, or the whole where there is none. Laws can have
changed what stands there. -/
structure Stand where
  layers : List Layer := []
  term : Expr
  change? : Option Change := none

/-- A computation that goes on with a value in the innermost of some layers. -/
def Stand.within (layers : List Layer) (value : Expr) (change? : Option Change := none) : Stand :=
  match layers with
  | [] => { term := value, change? }
  | .process .. :: _ => { layers, term := value, change? }
  | first :: rest => { layers := rest, term := first.fill value, change? }

/-- Where a computation stands after a law of the value in the hole, at which it stands. There is
none where a type speaks of the value. -/
def Stand.by? (stand : Stand) (hole : Hole) (law : Law) : KernelM (Option Stand) := do
  let (inner, outer) := stand.layers.span (!·.isProcess)
  unless inner.all (·.isFree) do return none
  let (here, _) := filled inner hole.value
  let (there, after) := filled inner law.1
  let sort ← match outer.head? with
    | some layer => layer.typeOfProcess
    | none => sorted (← inferType here)
  let change := Change.andThen stand.change? sort here there (hole.within inner sort law)
  return some (.within (after ++ outer) law.1 change)

/-- The whole where a computation stands, and each layer with what stands in it there. Where laws
changed something, there is the proof that the whole is this one. -/
def Stand.whole (stand : Stand) : KernelM (Expr × List Layer × Option Expr) := do
  let mut now := stand.term
  let mut change? := stand.change?
  let mut layers := #[]
  for layer in stand.layers do
    let there := layer.fill now
    if let .process _ _ _ before? := layer then
      if let some change := change? then
        let here := layer.fill layer.value
        let sort : Sorted := ⟨← inferType here, .succ .zero⟩
        let ⟨type, level⟩ ← layer.typeOfProcess
        change? := some <| .andThen before? sort here there <|
          { value := layer.value, type, level : Hole }.within [layer] sort (now, change.proof)
      else change? := before?
    layers := layers.push (layer.at now)
    now := there
  return (now, layers.toList, change?.map (·.proof))

/-! ## Sizes in code and in a text

The kernel does not stop at a call of code, nor at an operation, but where a value in it is not
known. Its static arguments are then values of sizes, and the kernel would compare them. So while
the proof is made a variable stands for the static arguments of each call in the code. The kernel
stops there, and the call goes on with its static arguments written in one way.

A loop in the tree of a text has an expression for its number of rounds. The kernel goes through the
first of `n + 1` rounds, and it stops at `1 + n` rounds, as code has them. So a variable stands for
that expression too, and the loop goes on with a number at which the kernel stops.

A text does not write the type of what is sent. What a loop collected in a known number of rounds
has at each position the type that the round of this position gives. The kernel reads the values at
these types, one after the other, and goes past the operation. So a variable stands for an
expression that is sent too. The kernel stops there, and the type is written in one way before the
operation is made. -/

/-- Variables for what has sizes in written code and in the tree of a text, each with what it stands
for. -/
structure Statics where
  unknowns : Array Expr := #[]
  values : Array Expr := #[]

/-- A term with the static arguments in it again. -/
def Statics.back (statics : Statics) (term : Expr) : Expr :=
  term.replaceFVars statics.unknowns statics.values

/-- What has sizes in a constructor of written code, or of the tree of a text, that is applied up to
it, and its type: the static arguments of a call or of an operation, and the number of rounds of a
loop, where that is not one number. And an expression that is sent, where it uses a name. -/
def staticsOf? (part : Expr) : Option (Expr × Name) := do
  let .app constructor statics := part | none
  let (type, sized) ← match constructor.getAppFnArgs with
    | (``Quod.Datum.Expression.function, #[_]) | (``Quod.Datum.Statement.op, #[_, _]) =>
      some (``Quod.Datum.StaticArgs, ``Quod.Datum.Size.mk)
    | (``Quod.Frontend.Stmt.loop, #[_, _]) | (``Quod.Frontend.Stmt.send, #[_]) =>
      some (``Quod.Frontend.Exp, ``Quod.Frontend.Exp.use)
    | _ => none
  guard (statics.find? (·.isAppOf sized)).isSome
  return (statics, type)

/-- Goes on with a term in which a variable stands for each part that has sizes, beside those for
which one stands already. What is made has these variables, and `Statics.back` puts the parts in
their place again. -/
def withStatics {α : Type} (statics : Statics) (term : Expr) (next : Expr → Statics → KernelM α) :
    KernelM α := do
  let found ← IO.mkRef (#[] : Array (Expr × Name))
  term.forEach fun part => do
    if let some (value, type) := staticsOf? part then
      unless statics.values.contains value || (← found.get).contains (value, type) do
        found.modify (·.push (value, type))
  let rec named : List (Expr × Name) → Statics → KernelM α
    | [], statics => do
      let term := term.replace fun part => do
        let (value, _) ← staticsOf? part
        return .app part.appFn! statics.unknowns[← statics.values.idxOf? value]!
      next term statics
    | (value, type) :: rest, { unknowns, values } =>
      withVariable `statics (.const type []) fun one =>
        named rest { unknowns := unknowns.push one, values := values.push value }
  named (← found.get).toList statics

/-! ## Laws of what is met -/

/-- What a law can ask for. -/
structure Prover where
  /-- A proof that two terms of a type are equal. -/
  equal : (type one other : Expr) → KernelM Expr
  /-- What values are read as at types, with the proof, where the values say it. -/
  read : (carrier types values : Expr) → KernelM (Option (Expr × Expr))
  /-- The value to which a term comes by computing and by laws, where it comes to one. -/
  value : (term : Expr) → KernelM (Option Expr)
  /-- What is known of the value in a hole. -/
  known : (hole : Hole) → KernelM (Option Law)
  /-- Whether a variable is a function that does the same as another one (`Alike`). -/
  isCalled : FVarId → Bool

/-- What is said of a value of the datum and of the value that it is at a type. -/
inductive Saying where
  /-- That it is read as this value. -/
  | read
  /-- That it is this value written. -/
  | written

/-- The statement, for a value that is `found` at a type. -/
def Saying.of (saying : Saying) (carrier type value found : Expr) : Expr :=
  let typed := mkApp2 (.const ``Demonstrandum.El []) carrier type
  match saying with
  | .read =>
    mkApp3 (.const ``Eq [1]) (.app (.const ``Option [.zero]) typed)
      (mkApp3 (.const ``Demonstrandum.decode []) carrier type value)
      (mkApp2 (.const ``some [.zero]) typed found)
  | .written =>
    mkApp3 (.const ``Eq [1]) (.app (.const ``Demonstrandum.Val []) carrier) value
      (mkApp3 (.const ``Demonstrandum.encode []) carrier type found)

/-- The law of values one after the other. -/
def Saying.lawOfList : Saying → Name
  | .read => ``Demonstrandum.decodeAll_cons
  | .written => ``Demonstrandum.cons_eq_encodeAll

/-- The law of a sequence that is given by its items. -/
def Saying.lawOfItems : Saying → Name
  | .read => ``Demonstrandum.decode_ofFn
  | .written => ``Demonstrandum.ofFn_eq_encode

/-- The constructor by which a recursor goes on at a computed value, with its fields. The kernel
goes on too at a number that is written as one, at a value of a structure, which it takes by its
parts, and at an equation of two sides that compute to one. -/
def caseOf? (info : RecursorVal) (value : Expr) : KernelM (Option (Name × Array Expr)) := do
  if let some (made, _, fields) ← constructor? value then return some (made.name, fields)
  if let some number := value.rawNatLit? then
    return some <| match number with
      | 0 => (``Nat.zero, #[])
      | number + 1 => (``Nat.succ, #[mkRawNatLit number])
  let some rule := info.rules[0]? | return none
  if info.k then
    let some (_, one, other) := (← computed (← inferType value)).eq? | return none
    unless ← same one other do return none
    return some (rule.ctor, #[])
  unless isNonRecStructure (← getEnv) info.getMajorInduct do return none
  return some (rule.ctor, (Array.range rule.nfields).map (.proj info.getMajorInduct · value))

/-- A term after one step at its head, where there is one. The kernel computes what a recursor or a
projection goes by, and no other part of the term. -/
def stepped? (term : Expr) : KernelM (Option Expr) := do
  let arguments := term.getAppArgs
  match term.getAppFn with
  | .lam .. => return some term.headBeta
  | .letE _ _ value body _ => return some ((body.instantiate1 value).beta arguments)
  | .mdata _ inner => return some (inner.beta arguments)
  | .proj _ index inner =>
    let some (_, _, fields) ← constructor? (← computed inner) | return none
    return some (fields[index]!.beta arguments)
  | .const name levels =>
    match (← getEnv).find? name with
    | some (.defnInfo info) =>
      return some ((info.value.instantiateLevelParams info.levelParams levels).beta arguments)
    | some (.recInfo info) =>
      let some value := arguments[info.getMajorIdx]? | return none
      let some (made, fields) ← caseOf? info (← computed value) | return none
      let some rule := info.rules.find? (·.ctor == made) | return none
      let before := arguments.extract 0 (info.numParams + info.numMotives + info.numMinors)
      let after := arguments.extract (info.getMajorIdx + 1) arguments.size
      return some ((rule.rhs.instantiateLevelParams info.levelParams levels).beta
        (before ++ fields ++ after))
    | _ => return none
  | _ => return none

/-- A term after steps at its head, as many as it takes until one of these functions stands there.
The kernel itself goes past the function. -/
def unfoldedTo (functions : List Name) (term : Expr) : KernelM (Option Expr) :=
  after 100 term
where
  /-- The term after at most so many steps. -/
  after : (steps : Nat) → (term : Expr) → KernelM (Option Expr)
    | 0, _ => return none
    | steps + 1, term => do
      if functions.any term.isAppOf then return some term
      let some next ← stepped? term | return none
      after steps next

/-- The function or the operation of an interpretation that a term of the interpreter is, applied to
its static arguments. -/
def called? (statics : Statics) (term : Expr) : KernelM (Option Expr) := do
  if term.isAppOfArity ``Demonstrandum.evalExpression 7 then
    let expression ← computed term.appArg!
    unless expression.isAppOf ``Quod.Datum.Expression.function do return none
    return ← unfoldedTo [``Demonstrandum.Interpretation.apply]
      (.app term.appFn! (statics.back expression))
  if term.isAppOfArity ``Bind.bind 6 && (term.getArg! 3).isAppOf ``Demonstrandum.Operation then
    return ← unfoldedTo [``Demonstrandum.Operation.ofValues] (statics.back term)
  return none

/-- The law of a call whose static arguments have a number that is not known, or a type at which the
kernel stops: it is the call at the same arguments, with each such number written in one way and
each such type computed. A type among them can be read off a round of a loop in the tree of a text.
The round is read as a whole, with every loop in it, so what has sizes is put in its place again.
What the law gives is a step after the call. So it has no such law again. -/
def callLaw? (prover : Prover) (statics : Statics) (term : Expr) : KernelM (Option Law) := do
  let places :=
    if term.isAppOfArity ``Demonstrandum.Interpretation.apply 5 then [3]
    else if term.isAppOfArity ``Demonstrandum.Operation.ofValues 6 then [3, 4]
    else []
  for place in places do
    let given := statics.back (term.getArg! place)
    let (other, isOpen) ← (plainly prover.value deepest given).run false
    if (isOpen || given != term.getArg! place) && given != other then
      let type ← inferType given
      let around := Expr.lam `given type
        (mkAppN term.getAppFn (term.getAppArgs.set! place (.bvar 0))) .default
      let some after ← stepped? (mkApp around other).headBeta | return none
      let hole ← holeOf term
      return some (after, ← Sorted.congr ⟨hole.type, hole.level⟩ type given other around
        (← prover.equal type given other))
  return none

/-- The number of items of an array that is given by them, their type and the items. -/
def itemsOf? : (fuel : Nat) → (array : Expr) → KernelM (Option (Expr × Expr × Expr))
  | 0, _ => return none
  | fuel + 1, array => do
    if array.isAppOfArity ``Array.ofFn 3 then
      let #[type, count, items] := array.getAppArgs | return none
      return some (count, type, items)
    match ← unfoldDefinition? array with
    | some next => itemsOf? fuel next.headBeta
    | none =>
      let next ← whnfCore array
      if next == array then return none else itemsOf? fuel next

/-- The law of what a loop reads at a round of sequences, of which the first is given by its items
and their number is not known. -/
def itemsLaw? (term : Expr) : KernelM (Option Law) := do
  unless term.isAppOfArity ``Demonstrandum.itemsAt 3 do return none
  let #[carrier, sequences, position] := term.getAppArgs | return none
  let sequences ← computed sequences
  unless sequences.isAppOfArity ``List.cons 3 do return none
  let first ← computed sequences.appFn!.appArg!
  unless first.isAppOfArity ``Demonstrandum.Val.sequence 2 do return none
  let some (count, _, items) ← itemsOf? 40 first.appArg! | return none
  unless ← isOpen count do return none
  let isRound := (← roundOf? (← computed position)).isSome
  let (place, same) ← if isRound then pure (position, natural.refl position) else plain position
  let some below ← below? place count | return none
  let proof := mkAppN (.const ``Demonstrandum.itemsAt_ofFn [])
    #[carrier, count, items, sequences.appArg!, position, place, same, below]
  let some (_, _, is) := (← inferType proof).eq? | return none
  return some (is, proof)

/-- The number of positions and the type of what is there, where a type is that of a function of
positions that gives one type at each. -/
def atPositionsOf? (type : Expr) : KernelM (Option (Expr × Expr)) := do
  let .forallE _ positions rest _ ← computed type | return none
  let .app (.const ``Fin _) count ← computed positions | return none
  withVariable `position positions fun position => do
    let there ← computed (rest.instantiate1 position)
    return if there.containsFVar position.fvarId! then none else some (count, there)

/-- The law of the items of a sequence that are carried over an equation of two types, at a
position. The kernel goes past the equation only where its two sides compute to one, and the number
of the items can be written in two ways in them. The item is the one at the same position. -/
def carriedLaw? (term : Expr) : KernelM (Option Law) := do
  let (.const ``Eq.rec [level, other], arguments) := (term.getAppFn, term.getAppArgs) | return none
  let some position := arguments[6]? | return none
  let carried := mkAppN term.getAppFn (arguments.extract 0 6)
  let items := arguments[3]!
  let some (count, type) ← atPositionsOf? (← inferType items) | return none
  let some (count', type') ← atPositionsOf? (← inferType carried) | return none
  unless ← same type type' do return none
  let some equal ← numbers? count' count | return none
  let item := Expr.app items (mkApp4 (.const ``Fin.cast []) count' count equal position)
  let alike := mkAppN (.const ``carried_same [other, level])
    #[arguments[0]!, arguments[1]!, arguments[4]!, arguments[2]!, items, arguments[5]!]
  let proof := mkAppN (.const ``items_alike [])
    #[type, count, count', equal, items, carried, alike, position]
  let rest := arguments.extract 7 arguments.size
  if rest.isEmpty then return some (item, proof)
  let hole ← holeOf term
  return some (mkAppN item rest, ← Sorted.congr ⟨hole.type, hole.level⟩ type (.app carried position)
    item (.lam `item type (mkAppN (.bvar 0) rest) .default) proof)

/-- The law of whether a position is below a number, where a variable stands in them: it is. -/
def belowLaw? (term : Expr) : KernelM (Option Law) := do
  unless term.hasFVar do return none
  let below? (decidable : Expr) : KernelM (Option Expr) := do
    let (``Nat.decLt, #[position, count]) := decidable.getAppFnArgs | return none
    KernelCases.below? position count
  if let (``Decidable.decide, #[statement, decidable]) := term.getAppFnArgs then
    let some below ← below? decidable | return none
    return some (.const ``true [],
      mkApp3 (.const ``decide_eq_true []) statement decidable below)
  let some below ← below? term | return none
  let statement := (← inferType term).appArg!
  let is := mkApp2 (.const ``Decidable.isTrue []) statement below
  let type := mkApp (.const ``Decidable []) statement
  return some (is, mkAppN (.const ``Subsingleton.elim [1])
    #[type, mkApp (.const ``instSubsingletonDecidable []) statement, term, is])

/-- The test of two naturals that a value is, computed after each number is written in one way, with
the proof that the value is this test. Whatever compares naturals does it by one of two functions,
and each is true of a number and itself. The kernel does not stop at a call of these, so the value
is to be given as it is written. -/
def testInOneWay? (value : Expr) : KernelM (Option (Expr × Expr)) := do
  let some test ← unfoldedTo [``Nat.beq, ``Nat.ble] value | return none
  let #[one, other] := test.getAppArgs | return none
  let test := test.getAppFn
  let (one', isOne) ← plain one
  let (other', isOther) ← plain other
  let itself (number isOne isOther : Expr) : Expr × Expr :=
    let itself := if test.isConstOf ``Nat.beq then ``Nat.beq_refl else ``Nat.ble_self_eq_true
    (.const ``true [], mkAppN (.const ``tested_itself [])
      #[test, .const itself [], one, other, number, isOne, isOther])
  if one' == other' then return some (itself one' isOne isOther)
  let is ← computed (mkApp2 test one' other')
  -- One number can be written in two ways, where only a round of a loop says that it is one.
  if (← constructor? is).isNone then
    if let some same ← numbers? one other then
      return some (itself other same (natural.refl other))
  return some (is,
    mkAppN (.const ``tested_alike []) #[test, one, one', other, other', isOne, isOther])

/-- Whether a type, or one in a list of types, has a sequence in it whose length the kernel does not
compute. -/
def hasOpen : (fuel : Nat) → (type : Expr) → KernelM Bool
  | 0, _ => return false
  | fuel + 1, type => do
    unless type.hasFVar do return false
    match (← computed type).getAppFnArgs with
    | (``List.cons, #[_, first, rest]) => hasOpen fuel first <||> hasOpen fuel rest
    | (``Quod.Datum.GroundTy.tuple, #[types]) => hasOpen fuel types
    | (``Quod.Datum.GroundTy.sequence, #[count, item]) =>
      isOpen count <||> withVariable `position (.app (.const ``Fin []) count) fun position =>
        hasOpen fuel (.app item position)
    | _ => return false

/-- Whether a value of the datum, or one in a list of values, has a sequence in it that is given by
its items and whose length the kernel does not compute. -/
def givesOpen : (fuel : Nat) → (value : Expr) → KernelM Bool
  | 0, _ => return false
  | fuel + 1, value => do
    unless value.hasFVar do return false
    match (← computed value).getAppFnArgs with
    | (``List.cons, #[_, first, rest]) => givesOpen fuel first <||> givesOpen fuel rest
    | (``Demonstrandum.Val.tuple, #[_, values]) => givesOpen fuel values
    | (``Demonstrandum.Val.sequence, #[_, array]) =>
      let some (count, _, items) ← itemsOf? 40 array |
        let (``Array.mk, #[_, values]) := (← computed array).getAppFnArgs | return false
        givesOpen fuel values
      isOpen count <||> withVariable `position (.app (.const ``Fin []) count) fun position =>
        givesOpen fuel (.app items position)
    | _ => return false

/-- Whether a term reads values at types, and the kernel does not compute the length of a sequence
among them. It would go through the first items of a length `n + 1`. -/
def readsOpen (term : Expr) : KernelM Bool := do
  unless term.isAppOfArity ``Demonstrandum.decodeAll 3 do return false
  hasOpen deepest (term.getArg! 1) <||> givesOpen deepest (term.getArg! 2)

/-- The law of values that are read at types, where the values say what is read. -/
def readLaw? (prover : Prover) (term : Expr) : KernelM (Option Law) := do
  let #[carrier, types, values] := term.getAppArgs | return none
  let some (found, proof) ← prover.read carrier types values | return none
  return some (mkApp2 (.const ``some [.zero]) (← inferType found) found, proof)

/-- The law of a term, where there is one. -/
def law? (prover : Prover) (statics : Statics) (term : Expr) : KernelM (Option Law) :=
  callLaw? prover statics term <||> itemsLaw? term <||> belowLaw? term

/-- The natural that there may be, for which a computation waits: what stands at this place in these
layers up to the one that goes on by the natural, and the layers from there. -/
def optional? : (layers : List Layer) → (value : Expr) → Option (Expr × List Layer)
  | [], _ | .process .. :: _, _ => none
  | layer :: rest, value =>
    match layer with
    | .recursor _ info arguments =>
      if info.name = ``Option.rec && arguments[0]!.isConstOf ``Nat then some (value, layer :: rest)
      else optional? rest (layer.fill value)
    | _ => optional? rest (layer.fill value)

/-- The law of a number of rounds that is there, where the kernel would go through the first rounds:
it is the same number, at which the kernel stops. -/
def roundsLaw? (count? : Expr) : KernelM (Option Law) := do
  let (``some, #[type, count]) := (← computed count?).getAppFnArgs | return none
  let some (other, proof) ← knownFirst? count | return none
  let there := mkApp (.const ``some [.zero]) type
  return some (mkApp there other, mkAppN (.const ``congrArg [.succ .zero, .succ .zero])
    #[type, mkApp (.const ``Option [.zero]) type, count, other, there, proof])

/-! ## Positions in a sequence of a known length -/

/-- A position reads as itself at the type of the numbers below its bound. -/
theorem decode_position (carrier : Demonstrandum.Carriers) {count : Nat} (position : Fin count) :
    Demonstrandum.decode carrier (.bounded count) (.nat position) = some position :=
  dite_eq_left position.isLt

/-- The position that a value is, at the type of the numbers below a bound. There may be none, as
below zero, and then the kernel finds that no number is one. -/
def positionAt? (type value : Expr) : KernelM (Option Expr) := do
  let (``Quod.Datum.GroundTy.bounded, #[count]) := type.getAppFnArgs | return none
  let (``Demonstrandum.Val.nat, #[_, number]) := (← computed value).getAppFnArgs | return none
  let .proj ``Fin 0 position ← computed number | return none
  unless ← same (← inferType position) (.app (.const ``Fin []) count) do return none
  return some position

/-- How many positions there are, where a type is that of the positions below a known number. -/
def positions? (type : Expr) : KernelM (Option Nat) := do
  let .app (.const ``Fin _) count ← computed type | return none
  return (← plain count).1.rawNatLit?

/-- How many items of two sequences are compared one by one, at most. -/
def mostItems : Nat := 64

/-- A proof of a statement at each of so many positions, one by one, or a value of a type. -/
def atEach (count : Nat) (statement : Expr → Expr) (prove : (position : Expr) → KernelM Expr)
    (level : Level := .zero) : KernelM Expr :=
  after count
where
  /-- The position that is so many after the one that a bound variable stands for. -/
  later (among : Nat) : (offset : Nat) → Expr
    | 0 => .bvar 0
    | offset + 1 =>
      mkApp2 (.const ``Fin.succ []) (mkRawNatLit (among + offset)) (later among offset)
  /-- The proof for the last positions, so many. -/
  after : (left : Nat) → KernelM Expr
    | 0 => return .app (.const ``atNone [level]) (holds 0)
    | left + 1 => do
      let place := mkRawNatLit (count - left - 1)
      let below := mkApp4 (.const ``LT.lt [.zero]) (.const ``Nat []) (.const ``instLTNat []) place
        (mkRawNatLit count)
      let some below ← decided? below
          (mkApp2 (.const ``Nat.decLt []) place (mkRawNatLit count))
        | throwError "no position: {below}"
      return mkApp4 (.const ``atFirstAndAfter [level]) (mkRawNatLit left) (holds (left + 1))
        (← prove (mkApp3 (.const ``Fin.mk []) (mkRawNatLit count) place below)) (← after left)
  /-- The statement at the last positions, so many. -/
  holds (left : Nat) : Expr :=
    .lam `position (.app (.const ``Fin []) (mkRawNatLit left))
      (statement (later left (count - left))) .default

/-- The number of items of an array that the kernel computes whole, their type, and the items as a
function of the position. -/
def listed? (array : Expr) : KernelM (Option (Expr × Expr × Expr)) := do
  let (``Array.mk, #[type, list]) := (← computed array).getAppFnArgs | return none
  let mut items := []
  let mut rest ← computed list
  while rest.isAppOfArity ``List.cons 3 do
    items := rest.appFn!.appArg! :: items
    rest ← computed rest.appArg!
  unless rest.isAppOf ``List.nil do return none
  let left ← IO.mkRef items.reverse
  let there ← atEach items.length (fun _ => type) (level := .succ .zero) fun _ =>
    left.modifyGet fun left => (left.head!, left.tail)
  return some (mkRawNatLit items.length, type, there)

/-- What is found at every position below a number, as a function, with a proof of what `statement`
says of a position and of what is found there. It is looked for at a variable for the position, and
where nothing is found and the number is known, at one position after the other. What is found is of
a `type` that can speak of the position. -/
def atPositions? (count : Expr) (type : Expr → Expr) (statement : (position found : Expr) → Expr)
    (find : (position : Expr) → KernelM (Option (Expr × Expr))) :
    KernelM (Option (Expr × Expr)) := do
  let found? ← withVariable `position (.app (.const ``Fin []) count) fun position => do
    let some (found, proof) ← find position | return none
    return some (← mkLambdaFVars #[position] found, ← mkLambdaFVars #[position] proof)
  if found?.isSome then return found?
  let some number := (← computed count).rawNatLit? | return none
  unless number ≤ mostItems do return none
  let proofs ← IO.mkRef #[]
  let isFound ← IO.mkRef true
  let found ← atEach number type (level := .succ .zero) fun position => do
    let some (found, proof) ← if ← isFound.get then find position else pure none
      | isFound.set false; return position
    proofs.modify (·.push proof)
    return found
  unless ← isFound.get do return none
  let places ← IO.mkRef (← proofs.get).toList
  let proof ← atEach number (fun position => statement position (.app found position)) fun _ =>
    places.modifyGet fun rest => (rest.head!, rest.tail)
  return some (found, proof)

/-! ## How far a computation comes -/

/-- How far a computation came. -/
inductive Reached where
  /-- To a whole value, whose head is a constructor, or to a function. -/
  | done
  /-- To a value whose constructor is not known, in the innermost layer. It may have a law, where a
  type speaks of the value. -/
  | stop (hole : Hole) (law? : Option Law)
  /-- To a loop whose number of rounds is not known. -/
  | loop
  /-- To a call of a function that does the same as another one. -/
  | call
  /-- To a variable for a position in a sequence of a known length. -/
  | position (place : FVarId)
  /-- To a whole that is not known, as it was computed: nothing in it waits for a constructor but by
  a natural or a list. -/
  | unknown (whole : Expr)

/-- The types whose values are written out where they are passed on (`passed`). -/
def writtenTypes : List Name :=
  [``List, ``Prod, ``Option, ``Except, ``Quod.Datum.Key, ``Demonstrandum.Val,
    ``Demonstrandum.Text.State]

/-- A value of a type as it is passed on: its constructors are written out, as far as the kernel
finds them. Else each place that reads the value computes it again, with all that it was made of. A
number, an array and a function stay as they are written, since the laws are of what they are. -/
def passed : (fuel : Nat) → (type term : Expr) → KernelM Expr
  | 0, _, term => return term
  | fuel + 1, type, term => do
    let type ← computed type
    unless writtenTypes.any type.isAppOf do return term
    let made ← computed term
    let some (info, parameters, fields) ← constructor? made | return term
    let mut rest ← inferType (mkAppN made.getAppFn parameters)
    let mut written := #[]
    for field in fields.extract 0 info.numFields do
      let .forallE _ first others _ := rest | return made
      let field ← if first.hasLooseBVars then pure field else passed fuel first field
      written := written.push field
      rest := others.instantiate1 field
    return mkAppN made.getAppFn (parameters ++ written)

/-- Where a computation stands after the process for which the first layer waits, where that
computes to this one: a value or a question. -/
def Stand.past? (stand : Stand) (process : Expr) : KernelM (Option Stand) := do
  let layer@(.process (.const name _) place arguments before?) :: layers := stand.layers
    | return none
  let some (_, _, _, ofValue, ofQuestion) := afterProcess.find? (·.1 = name) | return none
  let is := (stand.change?.map (·.proof)).getD ((← layer.typeOfProcess).refl layer.value)
  let (law, given) ← match process.getAppFnArgs with
    | (``PFunctor.FreeM.pure, given) =>
      pure (ofValue, #[← passed deepest arguments[1]! given.back!])
    | (``PFunctor.FreeM.liftBind, given) => pure (ofQuestion, given.drop (given.size - 2))
    | _ => return none
  -- The function that follows is the other one of the last two arguments.
  let next := arguments[7 - place]!
  let proof := mkAppN (.const law [])
    (arguments.extract 0 3 ++ #[layer.value] ++ given ++ #[is, next])
  let some (type, here, there) := (← inferType proof).eq? | return none
  let there := there.headBeta
  let change := Change.andThen before? ⟨type, .succ .zero⟩ here there proof
  return some { layers, term := there, change? := some change }

/-- How far a computation comes from where it stands. It goes on by laws and by what is known. -/
def reached (prover : Prover) (statics : Statics) :
    (fuel : Nat) → (stand : Stand) → KernelM (Reached × Stand)
  | 0, stand => throwError "a computation that waits for too many values: {stand.term}"
  | fuel + 1, stand => do
    let { layers, term, change? } := stand
    let onward (term : Expr) := reached prover statics fuel { stand with term }
    let byLaw (stand : Stand) (hole : Hole) (law : Law) : KernelM (Reached × Stand) := do
      let some stand ← stand.by? hole law | return (.stop hole (some law), stand)
      reached prover statics fuel stand
    if term.isAppOfArity ``Demonstrandum.rounds 7 then
      if ← isOpen (term.getArg! 3) then return (.loop, stand)
    if let some call ← called? statics term then return ← onward call
    if let some law ← law? prover statics term then return ← byLaw stand (← holeOf term) law
    if ← readsOpen term then
      let hole ← holeOf term
      let some law ← readLaw? prover term <||> prover.known hole | return (.stop hole none, stand)
      return ← byLaw stand hole law
    if term.isAppOfArity ``calledAt 6 then return (.call, stand)
    if ← isProcess layers term then
      if let some layer := processLayer? term change? then
        return ← reached prover statics fuel { layers := layer :: layers, term := layer.value }
      if let some next ← stepped? term then return ← onward next
    let stopped (value : Expr) : KernelM (Reached × Stand) := do
      match ← waiting false layers value with
      | .inl whole => return (.unknown whole, stand)
      | .inr (hole, layers) =>
        let stand := { stand with layers, term := hole.value }
        let some law ← prover.known hole | return (.stop hole none, stand)
        byLaw stand hole law
    let term ← computed term
    let done : KernelM (Reached × Stand) := do
      if let some stand ← stand.past? term then return ← reached prover statics fuel stand
      match layers with
      | [] => return (.done, { stand with term })
      | layer :: layers =>
        reached prover statics fuel { stand with layers, term := layer.fill term }
    match term.getAppFn with
    | .const name _ =>
      let some (.recInfo info) := (← getEnv).find? name | done
      let arguments := term.getAppArgs
      let some value := arguments[info.getMajorIdx]? | done
      if info.k then
        if let some law ← carriedLaw? term then return ← byLaw stand (← holeOf term) law
        let some position ← positionIn? (← inferType value) | return ← stopped term
        return (.position position, stand)
      let layer := .recursor term.getAppFn info arguments
      reached prover statics fuel { stand with layers := layer :: layers, term := value }
    | .proj type index inner =>
      let layer := .projection type index inner term.getAppArgs
      reached prover statics fuel { stand with layers := layer :: layers, term := inner }
    | .fvar id =>
      if statics.unknowns.contains term.getAppFn then
        let term := statics.back term
        let some (count?, layers) := optional? layers term | onward term
        if (← inferType term).isConstOf ``Quod.Datum.StaticArgs then return ← onward term
        let some law ← roundsLaw? count? | onward term
        byLaw { stand with layers, term := count? } (← holeOf count?) law
      else if prover.isCalled id then return (.call, stand)
      else if (← positions? (← id.getType)).isSome then return (.position id, stand)
      else stopped term
    | _ => done
where
  /-- Whether a process stands there: what goes on after one is given in the innermost layer, or
  the whole is one. -/
  isProcess : List Layer → Expr → KernelM Bool
    | .process .. :: _, _ => return true
    | [], term => return (← computed (← inferType term)).isAppOf ``PFunctor.FreeM
    | _, _ => return false
  /-- The position in a sequence of a known length that stands in an equation. A value that is
  carried over the equation is there as soon as the two sides of it compute to one. -/
  positionIn? (equation : Expr) : KernelM (Option FVarId) :=
    (collectFVars {} equation).fvarIds.findM? fun id => do
      return (← positions? (← id.getType)).isSome
  /-- At a value that is not known, the first layer that goes on by its constructor, with the hole
  in it, or the whole where there is none. Where the value goes on by a natural, it is given as it
  is written too. -/
  waiting (byNatural : Bool) : List Layer → Expr → KernelM (Expr ⊕ Hole × List Layer)
    | [], whole => return .inl whole
    | layer :: rest, value => do
      if ← layer.isEndless then
        return ← waiting (byNatural || layer.isByNatural) rest (layer.fill value)
      let written? := if byNatural then some layer.value else none
      return .inr ({ ← holeOf value with written? }, layer :: rest)

end

end DemonstrandumTests.KernelCases
