module

public import Quod.Datum.Def
public import Quod.Datum.Ground
public import QuodTests.Support.KernelCases.Numbers
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Util.ForEachExpr
public meta import QuodTests.Support.KernelCases.Numbers

/-!
How far the kernel computes a term in which variables stand, and what it waits for there
(`reached`).

A computation stops at a value whose constructor is not known, in the innermost of what goes on with
it (`Layer`). So it goes on from there with another value in that place, and nothing before it is
computed again. Some of what is met has a law, which says what it is.
-/

namespace QuodTests.KernelCases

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
def holeOf (value : Expr) : MetaM Hole := do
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
    (fuel : Nat) → (type term : Expr) → MetaM Expr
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

/-- What goes on with a value as soon as its constructor is known. The value stands in it as it is
written before it is computed. -/
inductive Layer where
  /-- A recursor with its arguments. It goes by the value of one of them. -/
  | recursor (head : Expr) (info : RecursorVal) (arguments : Array Expr)
  /-- A projection of a value, with what it is applied to. -/
  | projection (type : Name) (index : Nat) (value : Expr) (arguments : Array Expr)

/-- The value for which a layer waits, as it is written. -/
def Layer.value : Layer → Expr
  | .recursor _ info arguments => arguments[info.getMajorIdx]!
  | .projection _ _ value _ => value

/-- The layer with another value in it. -/
def Layer.at : Layer → (value : Expr) → Layer
  | .recursor head info arguments, value =>
    .recursor head info (arguments.set! info.getMajorIdx value)
  | .projection type index _ arguments, value => .projection type index value arguments

/-- The term that a layer is with this value in it. -/
def Layer.fill (layer : Layer) (value : Expr) : Expr :=
  match layer.at value with
  | .recursor head _ arguments => mkAppN head arguments
  | .projection type index value arguments => mkAppN (.proj type index value) arguments

/-- The layer with other terms in the place of variables. -/
def Layer.replace (layer : Layer) (variables terms : Array Expr) : Layer :=
  let replaced (term : Expr) : Expr := term.replaceFVars variables terms
  match layer with
  | .recursor head info arguments => .recursor head info (arguments.map replaced)
  | .projection type index value arguments =>
    .projection type index (replaced value) (arguments.map replaced)

/-- The layer for the variable `value` in the hole, with the variable `proof` that this is the
value. `inner` is what stands in the layer then. What a recursor is given after `inner` can have a
type that speaks of it. -/
def Layer.carried (hole : Hole) (value proof inner : Expr) (layer : Layer) : MetaM Layer := do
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

/-- Whether a layer goes on by a type whose values have constructors without end, as a natural and a
list have. -/
def Layer.isEndless : Layer → MetaM Bool
  | .recursor _ info _ => do
    let some (.inductInfo cases) := (← getEnv).find? info.getMajorInduct | return true
    return cases.isRec
  | .projection .. => return true

/-- Whether a layer goes on by a natural. -/
def Layer.isByNatural : Layer → Bool
  | .recursor _ info _ => info.getMajorInduct == ``Nat
  | .projection .. => false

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
  variables : Array Expr := #[]
  values : Array Expr := #[]

/-- A term with the static arguments in it again. -/
def Statics.back (statics : Statics) (term : Expr) : Expr :=
  term.replaceFVars statics.variables statics.values

/-- What has sizes in a constructor of written code, or of the tree of a text, that is applied up to
it, and its type: the static arguments of a call or of an operation, and the number of rounds of a
loop, where that is not one number. And an expression that is sent, where it uses a name. -/
def staticsOf? (part : Expr) : Option (Expr × Name) := do
  let .app constructor statics := part | none
  let (type, sized) ← match constructor.getAppFnArgs with
    | (``Quod.Datum.Expression.function, #[_]) | (``Quod.Datum.Statement.op, #[_, _]) =>
      some (``Quod.Datum.StaticArgs, ``Quod.Datum.Size.mk)
    | (`Quod.Frontend.Stmt.loop, #[_, _]) | (`Quod.Frontend.Stmt.send, #[_]) =>
      some (`Quod.Frontend.Exp, `Quod.Frontend.Exp.use)
    | _ => none
  guard (statics.find? (·.isAppOf sized)).isSome
  return (statics, type)

/-- Goes on with a term in which a variable stands for each part that has sizes. What is made has
these variables, and `Statics.back` puts the parts in their place again. -/
def withStatics {α : Type} (term : Expr) (next : Expr → Statics → MetaM α) : MetaM α := do
  let found ← IO.mkRef (#[] : Array (Expr × Name))
  term.forEach fun part => do
    if let some statics := staticsOf? part then
      unless (← found.get).contains statics do found.modify (·.push statics)
  let found ← found.get
  let values := found.map (·.1)
  let rec named : List (Expr × Name) → Array Expr → MetaM α
    | [], variables => do
      let term := term.replace fun part => do
        let (statics, _) ← staticsOf? part
        return .app part.appFn! variables[← values.idxOf? statics]!
      next term { variables, values }
    | (_, type) :: rest, variables => withVariable `statics (.const type []) fun one =>
      named rest (variables.push one)
  named found.toList #[]

/-! ## Laws of what is met -/

/-- What a law can ask for. -/
structure Prover where
  /-- A proof that two terms of a type are equal. -/
  equal : (type one other : Expr) → MetaM Expr
  /-- What values are read as at types, with the proof, where the values say it. -/
  read : (carrier types values : Expr) → MetaM (Option (Expr × Expr))
  /-- The value to which a term comes by computing and by laws, where it comes to one. -/
  value : (term : Expr) → MetaM (Option Expr)

/-- What a term is by a law, and the proof. -/
abbrev Law := Expr × Expr

/-- What is said of a value of the datum and of the value that it is at a type. -/
inductive Saying where
  /-- That it is read as this value. -/
  | read
  /-- That it is this value written. -/
  | written

/-- The statement, for a value that is `found` at a type. -/
def Saying.of (saying : Saying) (carrier type value found : Expr) : Expr :=
  let typed := mkApp2 (.const `Demonstrandum.El []) carrier type
  match saying with
  | .read =>
    mkApp3 (.const ``Eq [1]) (.app (.const ``Option [.zero]) typed)
      (mkApp3 (.const `Demonstrandum.decode []) carrier type value)
      (mkApp2 (.const ``some [.zero]) typed found)
  | .written =>
    mkApp3 (.const ``Eq [1]) (.app (.const `Demonstrandum.Val []) carrier) value
      (mkApp3 (.const `Demonstrandum.encode []) carrier type found)

/-- The law of values one after the other. -/
def Saying.lawOfList : Saying → Name
  | .read => `Demonstrandum.decodeAll_cons
  | .written => `Demonstrandum.cons_eq_encodeAll

/-- The law of a sequence that is given by its items. -/
def Saying.lawOfItems : Saying → Name
  | .read => `Demonstrandum.decode_ofFn
  | .written => `Demonstrandum.ofFn_eq_encode

/-- A term after one step at its head, where there is one. The kernel computes what a recursor or a
projection goes by, and no other part of the term. -/
def stepped? (term : Expr) : MetaM (Option Expr) := do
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
      let some (made, _, fields) ← constructor? (← computed value) | return none
      let some rule := info.rules.find? (·.ctor == made.name) | return none
      let before := arguments.extract 0 (info.numParams + info.numMotives + info.numMinors)
      let after := arguments.extract (info.getMajorIdx + 1) arguments.size
      return some ((rule.rhs.instantiateLevelParams info.levelParams levels).beta
        (before ++ fields ++ after))
    | _ => return none
  | _ => return none

/-- A term after steps at its head, as many as it takes until one of these functions stands there.
The kernel itself goes past the function. -/
def unfoldedTo (functions : List Name) (term : Expr) : MetaM (Option Expr) :=
  after 100 term
where
  /-- The term after at most so many steps. -/
  after : (steps : Nat) → (term : Expr) → MetaM (Option Expr)
    | 0, _ => return none
    | steps + 1, term => do
      if functions.any term.isAppOf then return some term
      let some next ← stepped? term | return none
      after steps next

/-- The function or the operation of an interpretation that a term of the interpreter is, applied to
its static arguments. -/
def called? (statics : Statics) (term : Expr) : MetaM (Option Expr) := do
  if term.isAppOfArity `Demonstrandum.evalExpression 7 then
    let expression ← computed term.appArg!
    unless expression.isAppOf ``Quod.Datum.Expression.function do return none
    return ← unfoldedTo [`Demonstrandum.Interpretation.apply]
      (.app term.appFn! (statics.back expression))
  if term.isAppOfArity ``Bind.bind 6 && (term.getArg! 3).isAppOf `Demonstrandum.Operation then
    return ← unfoldedTo [`Demonstrandum.Operation.ofValues] (statics.back term)
  return none

/-- The law of a call whose static arguments have a number that is not known, or a type at which the
kernel stops: it is the call at the same arguments, with each such number written in one way and
each such type computed. A type among them can be read off a round of a loop in the tree of a text.
The round is read as a whole, with every loop in it, so what has sizes is put in its place again.
What the law gives is a step after the call. So it has no such law again. -/
def callLaw? (prover : Prover) (statics : Statics) (term : Expr) : MetaM (Option Law) := do
  let places :=
    if term.isAppOfArity `Demonstrandum.Interpretation.apply 5 then [3]
    else if term.isAppOfArity `Demonstrandum.Operation.ofValues 6 then [3, 4]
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
def itemsOf? : (fuel : Nat) → (array : Expr) → MetaM (Option (Expr × Expr × Expr))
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
def itemsLaw? (term : Expr) : MetaM (Option Law) := do
  unless term.isAppOfArity `Demonstrandum.itemsAt 3 do return none
  let #[carrier, sequences, position] := term.getAppArgs | return none
  let sequences ← computed sequences
  unless sequences.isAppOfArity ``List.cons 3 do return none
  let first ← computed sequences.appFn!.appArg!
  unless first.isAppOfArity `Demonstrandum.Val.sequence 2 do return none
  let some (count, _, items) ← itemsOf? 40 first.appArg! | return none
  unless ← isOpen count do return none
  let isRound := (← roundOf? (← computed position)).isSome
  let (place, same) ← if isRound then pure (position, natural.refl position) else plain position
  let some below ← below? place count | return none
  let proof := mkAppN (.const `Demonstrandum.itemsAt_ofFn [])
    #[carrier, count, items, sequences.appArg!, position, place, same, below]
  let some (_, _, is) := (← inferType proof).eq? | return none
  return some (is, proof)

/-- The law of whether a position is below a number, where a variable stands in them: it is. -/
def belowLaw? (term : Expr) : MetaM (Option Law) := do
  unless term.hasFVar do return none
  let below? (decidable : Expr) : MetaM (Option Expr) := do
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
def testInOneWay? (value : Expr) : MetaM (Option (Expr × Expr)) := do
  let some test ← unfoldedTo [``Nat.beq, ``Nat.ble] value | return none
  let #[one, other] := test.getAppArgs | return none
  let test := test.getAppFn
  let (one', isOne) ← plain one
  let (other', isOther) ← plain other
  if one' == other' then
    let itself := if test.isConstOf ``Nat.beq then ``Nat.beq_refl else ``Nat.ble_self_eq_true
    return some (.const ``true [], mkAppN (.const ``tested_itself [])
      #[test, .const itself [], one, other, one', isOne, isOther])
  return some (← computed (mkApp2 test one' other'),
    mkAppN (.const ``tested_alike []) #[test, one, one', other, other', isOne, isOther])

/-- Whether a type, or one in a list of types, has a sequence in it whose length the kernel does not
compute. -/
def hasOpen : (fuel : Nat) → (type : Expr) → MetaM Bool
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
def givesOpen : (fuel : Nat) → (value : Expr) → MetaM Bool
  | 0, _ => return false
  | fuel + 1, value => do
    unless value.hasFVar do return false
    match (← computed value).getAppFnArgs with
    | (``List.cons, #[_, first, rest]) => givesOpen fuel first <||> givesOpen fuel rest
    | (`Demonstrandum.Val.tuple, #[_, values]) => givesOpen fuel values
    | (`Demonstrandum.Val.sequence, #[_, array]) =>
      let some (count, _, items) ← itemsOf? 40 array |
        let (``Array.mk, #[_, values]) := (← computed array).getAppFnArgs | return false
        givesOpen fuel values
      isOpen count <||> withVariable `position (.app (.const ``Fin []) count) fun position =>
        givesOpen fuel (.app items position)
    | _ => return false

/-- Whether a term reads values at types, and the kernel does not compute the length of a sequence
among them. It would go through the first items of a length `n + 1`. -/
def readsOpen (term : Expr) : MetaM Bool := do
  unless term.isAppOfArity `Demonstrandum.decodeAll 3 do return false
  hasOpen deepest (term.getArg! 1) <||> givesOpen deepest (term.getArg! 2)

/-- The law of values that are read at types, where the values say what is read. -/
def readLaw? (prover : Prover) (term : Expr) : MetaM (Option Law) := do
  let #[carrier, types, values] := term.getAppArgs | return none
  let some (found, proof) ← prover.read carrier types values | return none
  return some (mkApp2 (.const ``some [.zero]) (← inferType found) found, proof)

/-- The law of a term, where there is one. -/
def law? (prover : Prover) (statics : Statics) (term : Expr) : MetaM (Option Law) :=
  callLaw? prover statics term <||> itemsLaw? term <||> belowLaw? term

/-- The natural that there may be, for which a computation waits: what stands at this place in these
layers up to the one that goes on by the natural, and the layers from there. -/
def optional? : (layers : List Layer) → (value : Expr) → Option (Expr × List Layer)
  | [], _ => none
  | layer :: rest, value =>
    match layer with
    | .recursor _ info arguments =>
      if info.name = ``Option.rec && arguments[0]!.isConstOf ``Nat then some (value, layer :: rest)
      else optional? rest (layer.fill value)
    | .projection .. => optional? rest (layer.fill value)

/-- The law of a number of rounds that is there, where the kernel would go through the first rounds:
it is the same number, at which the kernel stops. -/
def roundsLaw? (count? : Expr) : MetaM (Option Law) := do
  let (``some, #[type, count]) := (← computed count?).getAppFnArgs | return none
  let some (other, proof) ← knownFirst? count | return none
  let there := mkApp (.const ``some [.zero]) type
  return some (mkApp there other, mkAppN (.const ``congrArg [.succ .zero, .succ .zero])
    #[type, mkApp (.const ``Option [.zero]) type, count, other, there, proof])

/-! ## Positions in a sequence of a known length -/

/-- How many positions there are, where a type is that of the positions below a known number. -/
def positions? (type : Expr) : MetaM (Option Nat) := do
  let .app (.const ``Fin _) count ← computed type | return none
  return (← plain count).1.rawNatLit?

/-- How many items of two sequences are compared one by one, at most. -/
def mostItems : Nat := 64

/-- A proof of a statement at each of so many positions, one by one, or a value of a type. -/
def atEach (count : Nat) (statement : Expr → Expr) (prove : (position : Expr) → MetaM Expr)
    (level : Level := .zero) : MetaM Expr :=
  after count
where
  /-- The position that is so many after the one that a bound variable stands for. -/
  later (among : Nat) : (offset : Nat) → Expr
    | 0 => .bvar 0
    | offset + 1 =>
      mkApp2 (.const ``Fin.succ []) (mkRawNatLit (among + offset)) (later among offset)
  /-- The proof for the last positions, so many. -/
  after : (left : Nat) → MetaM Expr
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
def listed? (array : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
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
    (find : (position : Expr) → MetaM (Option (Expr × Expr))) : MetaM (Option (Expr × Expr)) := do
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
  | done (value : Expr)
  /-- To a value whose constructor is not known, in the innermost of these layers. It may have a
  law. -/
  | stop (hole : Hole) (law : Option Law) (layers : List Layer)
  /-- To a loop whose number of rounds is not known, in the innermost of these layers. -/
  | loop (loop : Expr) (layers : List Layer)
  /-- To a variable for a position in a sequence of a known length. -/
  | position (place : FVarId)
  /-- To a value that is not known, and nothing waits for its constructor but by a natural or a
  list. -/
  | unknown (value : Expr)

/-- How far a computation comes that stands at this term, in the innermost of these layers. -/
def reached (prover : Prover) (statics : Statics) :
    (fuel : Nat) → (layers : List Layer) → (term : Expr) → MetaM Reached
  | 0, _, term => throwError "a computation that waits for too many values: {term}"
  | fuel + 1, layers, term => do
    if term.isAppOfArity `Demonstrandum.rounds 7 then
      if ← isOpen (term.getArg! 3) then return .loop term layers
    if let some call ← called? statics term then return ← reached prover statics fuel layers call
    if let some law ← law? prover statics term then return .stop (← holeOf term) law layers
    if ← readsOpen term then return .stop (← holeOf term) (← readLaw? prover term) layers
    let term ← computed term
    let done : MetaM Reached := do
      match layers with
      | [] => return .done term
      | layer :: rest => reached prover statics fuel rest (layer.fill term)
    match term.getAppFn with
    | .const name _ =>
      let some (.recInfo info) := (← getEnv).find? name | done
      let arguments := term.getAppArgs
      let some value := arguments[info.getMajorIdx]? | done
      if info.k then return ← apart layers term (← inferType value)
      reached prover statics fuel (.recursor term.getAppFn info arguments :: layers) value
    | .proj type index inner =>
      reached prover statics fuel (.projection type index inner term.getAppArgs :: layers) inner
    | .fvar id =>
      if statics.variables.contains term.getAppFn then
        let term := statics.back term
        let some (count?, rest) := optional? layers term | reached prover statics fuel layers term
        if (← inferType term).isConstOf ``Quod.Datum.StaticArgs then
          return ← reached prover statics fuel layers term
        let some law ← roundsLaw? count? | reached prover statics fuel layers term
        return .stop (← holeOf count?) law rest
      else if (← positions? (← id.getType)).isSome then return .position id
      else stopped false layers term
    | _ => done
where
  /-- At a value that is carried over an equation: as soon as the two sides of the equation compute
  to one it is there. -/
  apart (layers : List Layer) (term equation : Expr) : MetaM Reached := do
    let found? ← (collectFVars {} equation).fvarIds.findM? fun id => do
      return (← positions? (← id.getType)).isSome
    let some position := found? | stopped false layers term
    return .position position
  /-- At a value that is not known, the first layer that goes on by its constructor. Where the value
  goes on by a natural, it is given as it is written too. -/
  stopped (byNatural : Bool) : List Layer → Expr → MetaM Reached
    | [], value => return .unknown value
    | layer :: rest, value => do
      if ← layer.isEndless then
        return ← stopped (byNatural || layer.isByNatural) rest (layer.fill value)
      let written? := if byNatural then some layer.value else none
      return .stop { ← holeOf value with written? } none (layer :: rest)

end

end QuodTests.KernelCases
