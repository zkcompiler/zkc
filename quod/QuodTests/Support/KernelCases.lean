module

public import QuodTests.Support.KernelCases.Forms
public import QuodTests.Support.KernelCases.Stops
public meta import Lean.Util.FindExpr
public meta import QuodTests.Support.KernelCases.Forms
public meta import QuodTests.Support.KernelCases.Stops

/-!
Tactics for statements with variables that the kernel computes. `kernel_decides` proves one that it
decides whatever the variables are.

`kernel_cases` proves an equation of two computations that speak of what is not known: a value of a
variable, or what a variable interpretation gives a function. `kernel_rfl` closes an equation whose
two sides the kernel computes to one term. Here a side can stop at a value that is not known, and
the proof goes on by what is met there.

- The value decides how the side goes on: the outcome of a test, or whether a function has a value.
  Then there is a proof for each constructor of the value.
- It is a function or an operation of an interpretation at static arguments with a number that is
  not known. The number can be written in two ways on the two sides, and it is written in one.
- It is a test of two naturals of which one is not known. Then there is a proof for each outcome.
  The test is known again where the same numbers are written in another way.
- It is a loop whose number of rounds is not known. Where each round only gives a value, the loop
  gives these values (`Demonstrandum.rounds_values`). Else the other side is to stop at a loop too,
  and a round of the one does what a round of the other does, by the law of two such loops
  (`Demonstrandum.loops_alike`).
- It is what such a loop reads of a sequence at a round (`Demonstrandum.itemsAt_ofFn`), a sequence
  of a length that is not known that is read at its type (`Demonstrandum.decode_ofFn`), or whether a
  position is below a number that is not known.
- It is a position in a sequence of a known length. Then there is a proof for each position.

A number in which a variable stands is compared as a sum of products (`Numbers`). The tactics name
the laws and import none of them. So a test that needs one imports `Demonstrandum.Semantics.Loops`
and `Demonstrandum.Semantics.Types.Size`.

The tactics make a term, and the kernel checks it like any other. So a mistake here makes no false
theorem: it makes a proof that is refused, or none. And `kernel_cases` can fail at a true equation.
It has a proof for each constructor of a value, also for one that cannot be, as where a total
function gives nothing. Two loops are compared round by round, and what the rounds pass on is to
have one form in every round.

`kernel_cases` goes as follows. The kernel computes the left side and then the right one, and each
is kept with the place where it stopped (`Side`), so that it goes on from there. Where the
constructor of a value is taken, the equation that says so is kept, and every place where a side
stops at the same value again goes on by it. Where both sides have a constructor, each field is
compared, and two functions are compared at a variable. While the proof is made a variable stands
for what has sizes in code and in the tree of a text (`Statics`), so that the kernel stops there.
-/

namespace QuodTests.KernelCases

open Lean Meta Elab Tactic

public section

/-- What is made of a number and of a value at each position below it is one where the numbers are
and the values. -/
theorem made_alike {α β : Type} (make : (count : Nat) → (Fin count → α) → β) {count count' : Nat}
    (same : count = count') {one : Fin count → α} {other : Fin count' → α}
    (each : ∀ position, one position = other (position.cast same)) :
    make count one = make count' other := by
  subst same
  exact congrArg (make count) (funext each)

end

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
def known (facts : List Known) (value : Expr) : MetaM (Option Known) :=
  facts.findM? fun fact => do
    if trail fact.value [] == trail value [] then same fact.value value else return false

/-- What the value in a hole is by what is known, with the proof. A test of naturals can be known
where the numbers are written in another way, so it is looked for with each written in one way
too. -/
def knownAt (facts : List Known) (hole : Hole) : MetaM (Option (Expr × Expr)) := do
  if let some fact ← known facts hole.value then return some (fact.is, fact.proof)
  let some (test, alike) ← hole.written?.bindM testInOneWay? | return none
  if (← constructor? test).isSome then return some (test, alike)
  let some fact ← known facts test | return none
  let sort : Sorted := ⟨hole.type, hole.level⟩
  return some (fact.is, sort.trans hole.value test fact.is alike fact.proof)

/-! ## The proof -/

/-- A side of an equation. Its computation stands at `focus`, in the innermost of the layers. -/
structure Side where
  whole : Expr
  layers : List Layer := []
  focus : Expr

/-- A side of which nothing is computed. -/
def Side.of (term : Expr) : Side := { whole := term, focus := term }

/-- A side after it was computed, where it stopped at no value. -/
def Reached.side (reached : Reached) (side : Side) : Side :=
  match reached with
  | .done value | .unknown value => { side with layers := [], focus := value }
  | .loop focus layers => { side with layers, focus }
  | .stop .. | .position _ => side

/-- The end of a round in the proof for two loops: `next` and `next'` are variables for what follows
the round of each, and `agree` is a variable that they agree at two forms of the same values. The
forms of the items are taken from the first end that is met: the types of the values in them, and
each form as a function of the round and of the values. -/
structure Ending where
  round : Expr
  next : Expr
  next' : Expr
  agree : Expr
  state : Form
  state' : Form
  /-- Whether a value that the round alone gives stands in the forms as it is. -/
  stays : Bool
  items : IO.Ref (Option (Array Expr × Expr × Expr))

/-- Whether a value in an item is one that the round gives with what is known outside of the
loop. -/
def Ending.isKnown (ending : Ending) (value : Expr) : MetaM Bool := do
  unless ending.stays && value.hasFVar do return false
  let last := (← ending.round.fvarId!.getDecl).index
  (collectFVars {} value).fvarIds.allM fun id => return (← id.getDecl).index ≤ last

/-- Goes no further, since two rounds or two ends of a round are of two forms. -/
def unlike {α : Type} (message : MessageData) : MetaM α := throwError .tagged `unlike message

/-- What is known at a place of the proof. -/
structure Context' where
  statics : Statics := {}
  facts : List Known := []
  ends : List Ending := []

/-- A computed term that is a name of the datum: the text of it, where it has one. -/
def named? (term : Expr) : MetaM (Option String) := do
  let (``Quod.Datum.Key.mk, #[code]) := term.getAppFnArgs | return none
  return (← computed code).rawNatLit?.bind fun code => (Quod.Datum.Key.mk code).name?

/-- The constructors at the head of a term, so many deep, for a message. A name of the datum, a
number and a short term that has no constructor are shown as they are. -/
def heads : (depth : Nat) → (term : Expr) → MetaM MessageData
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
def apart {α : Type} (left right : Expr) : MetaM α := do
  throwError "the two sides are {← heads 5 left} and {← heads 5 right}"

/-- Goes no further, since a computation goes on by the position that this variable stands for. The
message has the variable as its tag. -/
def waits {α : Type} (position : FVarId) : MetaM α :=
  throwError .tagged position.name
    m!"a computation goes on by the position {Expr.fvar position} in a sequence"

/-- A proof of a statement at every value of a type. Where a computation goes on by the position in
a sequence of a known length, the positions are taken one by one. -/
def atEvery (name : Name) (type : Expr) (statement : Expr → Expr)
    (prove : (value : Expr) → MetaM Expr) : MetaM Expr :=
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
variable, nor of data with a variable, but for one number that is known and not large. -/
def sameAtOnce (type one other : Expr) : MetaM Bool := do
  let type ← computed type
  if type.isForall then return false
  if isData type && (one.hasFVar || other.hasFVar) then
    unless type.isConstOf ``Nat do return false
    let some number := (← plain one).1.rawNatLit? | return false
    return number ≤ mostCounted && (← plain other).1.rawNatLit? = some number
  same one other

/-- A side that stands at the value in the hole, in these layers, with another value in its place:
as a function of that value and of the proof that it is the same, the side after that and the proof
that it is this side. -/
def Side.along (sort : Sorted) (side : Side) (hole : Hole) (layers : List Layer) :
    MetaM ((is proof : Expr) → Side × Expr) :=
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
      let after : Side := match layers'.toList.map (·.replace #[value, proof] #[is, this]) with
        | [] => { whole := made, focus := is }
        | layer :: rest => { whole := made, layers := rest, focus := layer.fill is }
      (after, hole.carry property (sort.refl side.whole) is this)

/-- **A side goes on at a value**, by its law, by what is known of it, or with each of its
constructors. `next` proves the statement with what the side becomes in its place, and `join` puts
the proof that the side is that before it. -/
def goOn (sort : Sorted) (statement : Expr) (side : Side) (hole : Hole) (law : Option (Expr × Expr))
    (layers : List Layer) (context : Context') (next : Side → Context' → MetaM Expr)
    (join : (made proof rest : Expr) → Expr) : MetaM Expr := do
  let along ← side.along sort hole layers
  let onward (is this : Expr) (context : Context') : MetaM Expr := do
    let (after, proof) := along is this
    return join after.whole proof (← next after context)
  if let some (is, proof) := law then return ← onward is proof context
  if let some (is, proof) ← knownAt context.facts hole then return ← onward is proof context
  let test? ← hole.written?.bindM testInOneWay?
  let .const name levels := hole.type.getAppFn | throwError "no constructors: {hole.type}"
  let some (.inductInfo info) := (← getEnv).find? name
    | throwError "no constructors: {hole.type}"
  let parameters := hole.type.getAppArgs
  let motive ← withVariable `value hole.type fun value =>
    mkLambdaFVars #[value] (.forallE `is (hole.is value) statement .default)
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
def loopOf (loop : Expr) : MetaM Loop := do
  let #[_, _, state, count, items, round, start] := loop.getAppArgs | throwError "no loop: {loop}"
  let .lam _ _ item _ := items | throwError "the types of the items of a loop are {items}"
  if item.hasLooseBVars then throwError "the items of a loop have several types: {items}"
  return ⟨state, item, count, round, start⟩

/-- What the process of a loop is of: a vocabulary and an interpretation of it. -/
def processOf (loop : Expr) : MetaM (Array Expr) := do
  let monad := loop.getArg! 0
  let some process := monad.find? fun term =>
      [`Demonstrandum.Process, `Demonstrandum.signature].any (term.isAppOfArity · 2)
    | throwError "the loop is no process: {monad}"
  return process.getAppArgs

/-- The process around a loop, as a function of what stands in its place. -/
def Side.around (side : Side) : MetaM Expr := do
  return .lam `process (← inferType side.focus)
    (side.layers.foldl (fun value layer => layer.fill value) (.bvar 0)) .default

mutual

/-- A proof that two sides of one type are equal. -/
def equal : (fuel : Nat) → (type : Expr) → (left right : Side) → (context : Context') → MetaM Expr
  | 0, _, left, right, _ => apart left.whole right.whole
  | fuel + 1, type, left, right, context => do
    let sort ← sorted type
    if sort.type.isConstOf ``Nat then
      if let some proof ← numbers? left.whole right.whole then return proof
    if sort.type.isAppOfArity ``Array 1 then
      if let some (count, item, one) ← itemsOf? 40 left.whole then
        if let some (count', _, other) ← itemsOf? 40 right.whole then
          if ← isOpen count then
            let make := mkApp (.const ``Array.ofFn sort.type.getAppFn.constLevels!) item
            return ← made fuel item sort make count count' one other context
    -- Two functions are compared at a variable.
    let .forallE name domain rest _ := sort.type | sides fuel sort left right context
    let results ← withVariable name domain fun value => leveled (rest.instantiate1 value)
    let values ← atEvery name domain
      (fun value => mkApp3 (.const ``Eq [results]) (rest.instantiate1 value)
        (.app left.whole value) (.app right.whole value))
      fun value =>
        let there (side : Side) : Side := .of (mkApp side.whole value).headBeta
        equal fuel (rest.instantiate1 value) (there left) (there right) context
    return mkAppN (.const ``funext [← leveled domain, results])
      #[domain, .lam name domain rest .default, left.whole, right.whole, values]

/-- The proof for sides that are no functions: both are computed, the left one first. -/
def sides : (fuel : Nat) → (sort : Sorted) → (left right : Side) → (context : Context') →
    MetaM Expr
  | 0, _, left, right, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, context => do
    let statement := sort.equation left.whole right.whole
    let prover := proverAt fuel context
    let one ← gathered fuel context <| ← reached context.statics deepest left.layers left.focus
    if let .position position := one then return ← waits position
    if let .stop hole law layers := one then
      return ← goOn sort statement left hole (← law.bindM (· prover)) layers context
        (fun side context => sides fuel sort side right context)
        fun made proof rest => sort.trans left.whole made right.whole proof rest
    let left := one.side left
    let other ← gathered fuel context <| ← reached context.statics deepest right.layers right.focus
    if let .position position := other then return ← waits position
    if let .stop hole law layers := other then
      return ← goOn sort statement right hole (← law.bindM (· prover)) layers context
        (fun side context => sides fuel sort left side context)
        fun made proof rest =>
          sort.trans left.whole made right.whole rest (sort.symm right.whole made proof)
    let right := other.side right
    match one, other with
    | .done value, .done value' =>
      return sort.trans left.whole value right.whole (sort.refl value)
        (← fields fuel sort id [] value value' context)
    | .loop .., .loop .. => loops fuel sort left right context
    | _, _ =>
      if let .unknown value := one then
        if let .unknown value' := other then
          if let some ending := context.ends.find? fun ending =>
              value.getAppFn == ending.next && value'.getAppFn == ending.next' then
            return ← ended fuel ending value.appArg! value'.appArg! context
      -- A whole side goes on by what is known of it, or as a test of naturals in one way.
      let onward (isLeft : Bool) (value : Expr) (law : Option (Expr × Expr)) : MetaM Expr :=
        let hole : Hole := { value, type := sort.type, level := sort.level }
        if isLeft then
          goOn sort statement left hole law [] context
            (fun side context => sides fuel sort side right context)
            fun made proof rest => sort.trans left.whole made right.whole proof rest
        else
          goOn sort statement right hole law [] context
            (fun side context => sides fuel sort left side context)
            fun made proof rest =>
              sort.trans left.whole made right.whole rest (sort.symm right.whole made proof)
      for (reached, isLeft) in [(one, true), (other, false)] do
        if let .unknown value := reached then
          if (← known context.facts value).isSome then return ← onward isLeft value none
      if ← same left.whole right.whole then return sort.refl left.whole
      if sort.type.isConstOf ``Bool then
        for (side, isLeft) in [(left, true), (right, false)] do
          if let some alike ← testInOneWay? side.whole then
            return ← onward isLeft side.whole alike
      apart left.whole right.whole

/-- The value to which a side comes by computing, by laws and by what is known, with the proof that
the side is that. There is none where the side goes on in several ways. -/
def whole? : (fuel : Nat) → (sort : Sorted) → (side : Side) → (context : Context') →
    MetaM (Option (Expr × Expr))
  | 0, _, _, _ => return none
  | fuel + 1, sort, side, context => do
    match ← gathered fuel context <| ← reached context.statics deepest side.layers side.focus with
    | .done value | .unknown value => return some (value, sort.refl value)
    | .stop hole law layers =>
      let known? ← law.bindM (· (proverAt fuel context))
      let known? ← match known? with
        | some found => pure (some found)
        | none => knownAt context.facts hole
      let some (is, proof) := known? | return none
      let (after, step) := (← side.along sort hole layers) is proof
      let some (value, rest) ← whole? fuel sort after context | return none
      return some (value, sort.trans side.whole after.whole value step rest)
    | .loop .. | .position _ => return none

/-- How far a computation came, where a loop that passes nothing on, and of which each round only
gives a value, has a law: it gives the values. -/
def gathered : (fuel : Nat) → (context : Context') → (reached : Reached) → MetaM Reached
  | 0, _, reached => return reached
  | fuel + 1, context, reached => do
    let .loop focus layers := reached | return reached
    let loop ← loopOf focus
    unless (← formOf loop.start).1.types.isEmpty do return reached
    let law? ← withVariable `round (.app (.const ``Fin []) loop.count) fun round => do
      let there := mkApp2 loop.round round loop.start
      let some (value, is) ← whole? fuel (← sorted (← inferType there)) (.of there.headBeta) context
        | return none
      unless value.isAppOf `PFunctor.FreeM.pure do return none
      let .app (.app _ state) item ← computed value.appArg! | return none
      unless ← same state loop.start do return none
      return some (← mkLambdaFVars #[round] item, ← mkLambdaFVars #[round] is)
    let some (item, only) := law? | return reached
    let proof := mkAppN (.const `Demonstrandum.rounds_values []) ((← processOf focus) ++
      #[loop.state, loop.count, focus.getArg! 4, loop.round, loop.start, item, only])
    let some (_, _, is) := (← inferType proof).eq? | return reached
    return .stop (← holeOf focus) (some fun _ => return some (is, proof)) layers

/-- What a law can ask for at this place of the proof. -/
def proverAt : (fuel : Nat) → (context : Context') → Prover
  | 0, _ => { equal := fun _ one other => apart one other, read := fun _ _ _ => return none }
  | fuel + 1, context =>
    { equal := fun type one other => equal fuel type (.of one) (.of other) context
      read := fun carrier types values => readAll fuel carrier types values context }

/-- What values are read as at types, one after the other, with the proof. -/
def readAll : (fuel : Nat) → (carrier types values : Expr) → (context : Context') →
    MetaM (Option (Expr × Expr))
  | 0, _, _, _, _ => return none
  | fuel + 1, carrier, types, values, context => do
    let types ← computed types
    let values ← computed values
    let all (types : Expr) : Expr := mkApp2 (.const `Demonstrandum.ElAll []) carrier types
    match types.getAppFnArgs, values.getAppFnArgs with
    | (``List.nil, _), (``List.nil, _) =>
      let none := Expr.const ``Unit.unit []
      let there := mkApp2 (.const ``some [.zero]) (all types) none
      return some (none, mkApp2 (.const ``Eq.refl [1])
        (.app (.const ``Option [.zero]) (all types)) there)
    | (``List.cons, #[_, type, types]), (``List.cons, #[_, value, values]) =>
      let some (first, one) ← read fuel carrier type value context | return none
      let some (others, rest) ← readAll fuel carrier types values context | return none
      let typed := mkApp4 (.const ``Prod.mk [.zero, .zero])
        (mkApp2 (.const `Demonstrandum.El []) carrier type) (all types) first others
      return some (typed, mkAppN (.const `Demonstrandum.decodeAll_cons [])
        #[carrier, type, types, value, values, first, others, one, rest])
    | _, _ => return none

/-- What a value is read as at a type, with the proof: a sequence whose length is not known by the
law of one that is given by its items, and any other value by computing. -/
def read : (fuel : Nat) → (carrier type value : Expr) → (context : Context') →
    MetaM (Option (Expr × Expr))
  | 0, _, _, _, _ => return none
  | fuel + 1, carrier, type, value, context => do
    let type ← computed type
    let value ← computed value
    match type.getAppFnArgs, value.getAppFnArgs with
    | (``Quod.Datum.GroundTy.tuple, #[types]), (`Demonstrandum.Val.tuple, #[_, values]) =>
      if ← hasOpen fuel types then return ← readAll fuel carrier types values context
    | (``Quod.Datum.GroundTy.sequence, #[length, item]),
        (`Demonstrandum.Val.sequence, #[_, array]) =>
      if ← isOpen length then
        let some (count, _, items) ← itemsOf? 40 array | return none
        let some same ← numbers? length count | return none
        let found? ← withVariable `position (.app (.const ``Fin []) length) fun position => do
          let there := .app items (mkApp4 (.const ``Fin.cast []) length count same position)
          let some (value, proof) ← read fuel carrier (.app item position) there context
            | return none
          return some (← mkLambdaFVars #[position] value, ← mkLambdaFVars #[position] proof)
        let some (found, each) := found? | return none
        return some (found, mkAppN (.const `Demonstrandum.decode_ofFn [])
          #[carrier, count, length, same, item, items, found, each])
    | _, _ => pure ()
    let there := mkApp3 (.const `Demonstrandum.decode []) carrier type value
    let some (found, proof) ← whole? fuel (← sorted (← inferType there)) (.of there) context
      | return none
    let (``some, #[_, found]) := found.getAppFnArgs | return none
    return some (found, proof)

/-- The proof that what stands around two computed values is the same: their constructor is one, and
the fields are compared. `fixed` are the types, as functions of the value, that are to be as they
are when a part of the value is another: those of what is given after it. Where such a type changes
with a field, the fields of that field are compared. -/
def fields : (fuel : Nat) → (sort : Sorted) → (around : Expr → Expr) →
    (fixed : List (Expr → Expr)) → (one other : Expr) → (context : Context') → MetaM Expr
  | 0, _, _, _, one, other, _ => apart one other
  | fuel + 1, sort, around, fixed, one, other, context => do
    let some (info, parameters, ours) ← constructor? one |
      if ← same one other then return sort.refl (around one) else apart one other
    let theirs := other.getAppArgs.extract info.numParams other.getAppNumArgs
    unless one.getAppFn == other.getAppFn && ours.size = theirs.size do apart one other
    -- Two names are shown as names, and not as the numbers of which they are made.
    if (← named? one).isSome then
      unless ← same one other do apart one other
    if one.isAppOfArity ``Quod.Datum.GroundTy.sequence 2 && fixed.isEmpty then
      unless ← sameAtOnce natural.type ours[0]! theirs[0]! do
        return ← made fuel (.const ``Quod.Datum.GroundTy []) sort one.getAppFn ours[0]! theirs[0]!
          ours[1]! theirs[1]! context
    let whole (fields : Array Expr) : Expr := around (mkAppN one.getAppFn (parameters ++ fields))
    let mut now := ours
    let mut proof := sort.refl (whole ours)
    let mut type ← inferType (mkAppN one.getAppFn parameters)
    for index in [0:ours.size] do
      let .forallE _ fieldType rest _ := type | throwError "no function: {type}"
      let field := ours[index]!
      let its := theirs[index]!
      let next := now.set! index its
      type := rest.instantiate1 its
      let alike ← if field == its then pure true else sameAtOnce fieldType field its
      unless alike do
        let before := now
        let put (field : Expr) : Expr :=
          mkAppN one.getAppFn (parameters ++ before.set! index field)
        let after := if rest.hasLooseBVars then [rest.instantiate1] else []
        let fixed := after ++ fixed.map (· ∘ put)
        let isFixed ← withVariable `field fieldType fun other =>
          fixed.allM fun type => same (type other) (type field)
        let step ← if isFixed then do
            let there := Expr.lam `field fieldType (around (put (.bvar 0))) .default
            let same ← equal fuel fieldType (.of field) (.of its) context
            sort.congr fieldType field its there same
          else fields fuel sort (around ∘ put) fixed (← computed field) (← computed its) context
        proof := sort.trans (whole ours) (whole now) (whole next) proof step
      now := next
    return proof

/-- The proof for two things that are made of a number, which is not known, and of a value at each
position below it. -/
def made : (fuel : Nat) → (item : Expr) → (sort : Sorted) →
    (make count count' one other : Expr) → (context : Context') → MetaM Expr
  | 0, _, _, _, _, _, one, other, _ => apart one other
  | fuel + 1, item, sort, make, count, count', one, other, context => do
    let some same ← numbers? count count' | apart count count'
    let there (position : Expr) : Expr :=
      .app other (mkApp4 (.const ``Fin.cast []) count count' same position)
    let each ← atEvery `position (mkApp (.const ``Fin []) count)
      (fun position => mkApp3 (.const ``Eq [.succ .zero]) item (.app one position)
        (there position))
      fun position => equal fuel item (.of (mkApp one position).headBeta)
        (.of (there position).headBeta) context
    return mkAppN (.const ``made_alike [])
      #[item, sort.type, make, count, count', same, one, other, each]

/-- **The proof for two loops** whose number of rounds is not known, by the law of two loops over
the same values. Their states are two forms of the same values, which are read off the first states,
and so are the items, which are read off the end of a round. A value that the round alone gives
stands in the form of the items as it is, but where two ends of a round give two of them. -/
def loops : (fuel : Nat) → (sort : Sorted) → (left right : Side) → (context : Context') →
    MetaM Expr
  | 0, _, left, right, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, context => do
    try loopsWith fuel sort left right true context catch problem =>
      unless problem.toMessageData.hasTag (· == `unlike) do throw problem
      loopsWith fuel sort left right false context

/-- The proof for two loops, where `stays` says whether what the round alone gives stands in the
form of the items as it is. -/
def loopsWith : (fuel : Nat) → (sort : Sorted) → (left right : Side) → (stays : Bool) →
    (context : Context') → MetaM Expr
  | 0, _, left, right, _, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, stays, context => do
    let one ← loopOf left.focus
    let other ← loopOf right.focus
    let some count ← numbers? one.count other.count
      | throwError "two loops have {one.count} and {other.count} rounds"
    let (state, values) ← formOf one.start
    let (state', values') ← formOf other.start
    unless state.types.size = state'.types.size do
      throwError "the states of two loops have {state.types.size} and {state'.types.size} values"
    for (one, other) in values.zip values' do
      unless ← same one other do throwError "two loops begin with {one} and {other}"
    let items ← IO.mkRef none
    -- What the items are made of is known at the end of a round, so variables stand for it.
    let form (given item : Expr) : Expr :=
      .forallE `round (.app (.const ``Fin []) one.count) (.forallE `given given item .default)
        .default
    withVariable `W (.sort (.succ .zero)) fun given => do
    withVariable `item (form given one.item) fun item => do
    withVariable `item' (form given other.item) fun item' => do
      let law := mkAppN (.const `Demonstrandum.loops_alike []) ((← processOf left.focus) ++
        #[one.state, other.state, packedType state.types, one.item, other.item, given,
          sort.type.appArg!, one.count, other.count, count, state.function, state'.function, item,
          item', one.round, other.round, ← left.around, ← right.around])
      let premise (type : Expr) : MetaM (Expr × Expr) := do
        let .forallE _ premise rest _ := type | throwError "the law of two loops: {type}"
        return (premise, rest)
      let (leaves, rest) ← premise (← inferType law)
      let (leaves', rest) ← premise rest
      let (step, rest) ← premise rest
      -- What stands around a loop leaves its nodes in front by computation.
      let inFront (statement : Expr) : MetaM Expr := do
        let .forallE _ node (.forallE _ next equation _) _ := statement
          | throwError "the law of two loops: {statement}"
        return .lam `node node (.lam `next next (sort.refl equation.appFn!.appArg!) .default)
          .default
      let step ← withVariables 6 step fun variables => do
        let #[round, _, _, next, next', agree] := variables
          | throwError "the law of two loops: {step}"
        let ending : Ending := { round, next, next', agree, state, state', stays, items }
        let some (type, one, other) := (step.getForallBody.instantiateRev variables).eq?
          | throwError "the law of two loops: {step}"
        mkLambdaFVars variables (← equal fuel type (.of one.headBeta) (.of other.headBeta)
          { context with ends := ending :: context.ends })
      let some (types, form, form') ← items.get
        | throwError "no round of a loop comes to its end"
      let put (term : Expr) : Expr :=
        term.replaceFVars #[given, item, item'] #[packedType types, form, form']
      let start := packed state.types values
      let (after, _) ← premise ((put rest).bindingBody!.instantiate1 start)
      let after ← withVariables 2 after fun variables => do
        let some (type, one, other) := (after.getForallBody.instantiateRev variables).eq?
          | throwError "the law of two loops: {after}"
        mkLambdaFVars variables (← equal fuel type (.of one.headBeta) (.of other.headBeta) context)
      return mkAppN (put law)
        #[put (← inFront leaves), put (← inFront leaves'), put step, start, after]

/-- **The proof at the end of a round**: what follows agrees at states and items that are two forms
of the same values. -/
def ended : (fuel : Nat) → (ending : Ending) → (pair pair' : Expr) → (context : Context') →
    MetaM Expr
  | 0, _, pair, pair', _ => apart pair pair'
  | fuel + 1, ending, pair, pair', context => do
    let (.app (.app make state) item, .app (.app _ state') item') :=
        (← computed pair, ← computed pair') | apart pair pair'
    let (form, values) ← formOf state
    let (form', values') ← formOf state'
    unless (← form.same ending.state) && (← form'.same ending.state') do
      throwError "a round of a loop ends in a state of another form than it began in"
    let (one, given) ← formOf item ending.isKnown
    let (other, given') ← formOf item' ending.isKnown
    let (one, other, given, given') ← together one other given given'
    let made (form : Form) : MetaM Expr := mkLambdaFVars #[ending.round] form.function
    match ← ending.items.get with
    | none => ending.items.set (some (one.types, ← made one, ← made other))
    | some (types, first, first') =>
      unless types.size = one.types.size && (← same first (← made one)) &&
          (← same first' (← made other)) do
        unlike "the rounds of a loop end with items of two forms"
    let types := form.types ++ one.types
    let theirs := values' ++ given'
    -- What follows the left side, at so many values.
    let following (values : Array Expr) : Expr :=
      mkApp ending.next (mkApp2 make (form.at (values.extract 0 form.types.size))
        (one.at (values.extract form.types.size values.size)))
    let first := following (values ++ given)
    let sort ← sorted (← inferType first)
    let mut now := values ++ given
    let mut proof := sort.refl first
    for (type, index) in types.zipIdx do
      let next := now.set! index theirs[index]!
      unless ← same now[index]! theirs[index]! do
        let step ← equal fuel type (.of now[index]!) (.of theirs[index]!) context
        let around := Expr.lam `value type (following (now.set! index (.bvar 0))) .default
        proof := sort.trans first (following now) (following next) proof
          (← sort.congr type now[index]! theirs[index]! around step)
      now := next
    return sort.trans first (following now) (mkApp ending.next' pair') proof
      (mkApp2 ending.agree (packed form.types values') (packed one.types given'))

end

/-! ## Tactics -/

/-- The value to which a computation comes by computing and by laws, with the proof that it does. -/
def comesTo? (computation : Expr) : MetaM (Option (Expr × Expr)) :=
  withStatics computation fun computation statics => do
    let sort ← sorted (← inferType computation)
    let found ← whole? deepest sort (.of computation) { statics }
    return found.map fun (value, proof) => (statics.back value, statics.back proof)

/-- Gives the main goal this proof of what it says. -/
def closed (proof : (statement : Expr) → MetaM Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    withLCtx (← instantiateLCtxMVars (← getLCtx)) (← getLocalInstances) do
      goal.assign (← proof (← instantiateMVars (← goal.getType)))
  replaceMainGoal []

/-- Closes an equation of two computations. The kernel computes both sides, and where one stops the
proof goes on by what is met there. -/
elab "kernel_cases" : tactic => closed fun statement =>
  withStatics statement fun statement statics => do
    let some (type, left, right) := statement.eq?
      | throwError "kernel_cases: the goal is no equation"
    return statics.back (← equal deepest type (.of left) (.of right) { statics })

/-- Proves a statement that the kernel decides. Variables may stand in it. -/
elab "kernel_decides" : tactic => closed fun statement => do
  let some proof ← decided? statement (← synthInstance (mkApp (.const ``Decidable []) statement))
    | throwError "kernel_decides: the kernel does not find that{indentExpr statement}"
  return proof

/-- Gives what there is, where the goal says that there is something to which a computation comes
(`∃ x, computation = f x ∧ …`): what `value` finds, with a proof that the computation comes to it.
What the goal says of it besides is the goal after it. -/
def give (value : (computation : Expr) → MetaM (Expr × Expr)) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := (← unfoldDefinition? target).getD target
    let (``Exists, #[type, property]) := target.getAppFnArgs
      | throwError "the goal does not say that there is something"
    let .lam _ _ body _ := property | throwError "nothing says what there is"
    let (``And, #[found, _]) := body.getAppFnArgs | throwError "nothing says what there is"
    let some (_, computation, _) := found.eq? | throwError "nothing says what there is"
    let (there, proof) ← value computation
    let (``And, #[found, rest]) := (property.beta #[there]).getAppFnArgs | unreachable!
    let next ← mkFreshExprSyntheticOpaqueMVar rest
    goal.assign <| mkApp4 (.const ``Exists.intro [← leveled type]) type property there <|
      mkApp4 (.const ``And.intro []) found rest proof next
    replaceMainGoal [next.mvarId!]

end

end QuodTests.KernelCases
