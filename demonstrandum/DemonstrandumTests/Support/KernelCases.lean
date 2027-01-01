module

public import DemonstrandumTests.Support.KernelCases.Sides
public meta import DemonstrandumTests.Support.KernelCases.Sides

/-!
Tactics for statements with variables that the kernel computes. `kernel_decides` proves one that it
decides whatever the variables are.

`kernel_cases` proves an equation of two computations that speak of what is not known: a value of a
variable, or what a variable interpretation gives a function. `kernel_rfl` closes an equation whose
two sides the kernel computes to one term. Here a side can stop at a value that is not known, and
the proof goes on by what is met there.

- The value decides how the side goes on: the outcome of a test, or whether a function has a value.
  Then there is a proof for each constructor of the value.
- It is a function or an operation of an interpretation at static arguments that are not known, a
  number or a type. The two sides can have them written in two ways, and they are written in one.
- It is a test of two naturals of which one is not known. Then there is a proof for each outcome.
  The test is known again where the same numbers are written in another way, and a test of a number
  with itself is true.
- It is a loop whose number of rounds is not known. Where each round only gives a value, the loop
  gives these values (`Demonstrandum.rounds_values`). Else the other side is to stop at a loop too,
  and a round of the one does what a round of the other does, by the law of two such loops
  (`Demonstrandum.loops_alike`). That the two begin with equal values is proved like any other
  equation.
- It is what such a loop reads of a sequence at a round (`Demonstrandum.itemsAt_ofFn`), a value that
  is read at its type and has a sequence in it of a length that is not known
  (`Demonstrandum.decode_ofFn`), an item of a sequence that is carried over an equation of two
  types, in which the number of the items is written in two ways (`carriedLaw?`), or whether a
  position is below a number that is not known.
- It is a position in a sequence of a known length. Then there is a proof for each position.
- It is a call of one of two functions of which it is given that they do the same (`Alike`). Then
  the other side is to stop at a call of the other one, at the same numbers and values, and the two
  go on at each thing that these calls can give (`Alike.calls`). Where the left side makes no such
  call, the right side goes into the one that it makes, if it is given what that function is.

A number in which a variable stands is compared as a sum of products (`Numbers`).

The tactics make a term, and the kernel checks it like any other. So a mistake here makes no false
theorem: it makes a proof that is refused, or none. And `kernel_cases` can fail at a true equation.
It has a proof for each constructor of a value, also for one that cannot be, as where a total
function gives nothing. Two loops are compared round by round, and what the rounds pass on is to
have one form in every round.

Where one of two loops is that of a text and the other is not, a value of the datum that the rounds
pass on is compared as one of its type: at a value of another type the code can end with a fault
where the text goes on. The type is the one that the text gives the name before the round
(`Demonstrandum.Text.Names.round`), and it can be another one in each round. What any other two
loops pass on is compared at any value. A value in an item is compared as one of a type where the
type is read off the value, and else at any value. What an item has in it that the round alone gives
is known after the loop too.

`kernel_cases` goes as follows. The kernel computes the left side and then the right one, and each
is kept with the place where it stopped (`Side`), so that it goes on from there. What goes on after
a process stays as it is written until the process is known (`Stops`). Where the constructor of a
value is taken, the equation that says so is kept, and every place where a side stops at the same
value again goes on by it. Where both sides have a constructor, each field is compared, and two
functions are compared at a variable. While the proof is made a variable stands for what has sizes
in code and in the tree of a text (`Statics`), so that the kernel stops there.
-/

namespace DemonstrandumTests.KernelCases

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

/-! ## The proof -/

mutual

/-- A proof that two sides of one type are equal. -/
def equal : (fuel : Nat) → (type : Expr) → (left right : Side) → (context : Context') → KernelM Expr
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
    KernelM Expr
  | 0, _, left, right, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, context => do
    let one ← left.come (← far fuel left.toStand context)
    if let .position position := one.reached then return ← waits position
    let whole := left.whole
    let left := one.side
    -- A side goes on at a value, and the other side stays as it is.
    let fromLeft (left right : Side) (hole : Hole) (law? : Option Law) : KernelM Expr :=
      goOn sort (sort.equation left.whole right.whole) left hole law? context
        (fun left context => sides fuel sort left right context)
        fun made proof rest => sort.trans left.whole made right.whole proof rest
    let fromRight (left right : Side) (hole : Hole) (law? : Option Law)
        (context : Context' := context) : KernelM Expr :=
      goOn sort (sort.equation left.whole right.whole) right hole law? context
        (fun right context => sides fuel sort left right context)
        fun made proof rest =>
          sort.trans left.whole made right.whole rest (sort.symm right.whole made proof)
    if let .stop hole law? := one.reached then
      return one.back sort whole right.whole true (← fromLeft left right hole law?)
    let other ← right.come (← far fuel right.toStand context)
    if let .position position := other.reached then return ← waits position
    let whole' := right.whole
    let right := other.side
    let back (rest : Expr) : Expr :=
      one.back sort whole whole' true (other.back sort left.whole whole' false rest)
    if let .stop hole law? := other.reached then return back (← fromRight left right hole law?)
    -- The right side goes into what it calls, where the left side makes no such call.
    let inward (context : Context') : KernelM Expr := do
      let hole ← holeOf right.term
      let some made ← context.into? right.term fun law context =>
          fromRight left right hole (some law) context
        | context.apart left.whole right.whole
      return back made
    match one.reached, other.reached with
    | .done, .done => return back (← fields fuel sort id [] left.whole right.whole context)
    | .loop, .loop => return back (← loops fuel sort left right context)
    | .call, .call =>
      match ← calls fuel sort left right context with
      | .ok proof => return back proof
      | .error problem => inward { context with problem? := problem }
    | _, .call => inward context
    | .call, _ => context.apart left.whole right.whole
    | one, other =>
      if let (.unknown value, .unknown value') := (one, other) then
        if let some ending := context.ends.find? fun ending =>
            value.getAppFn == ending.next && value'.getAppFn == ending.next' then
          return back (← ended fuel ending value.appArg! value'.appArg! context)
      -- A whole side goes on by what is known of it, or as a test of naturals in one way.
      let hole (value : Expr) : Hole := { value, type := sort.type, level := sort.level }
      if let .unknown value := one then
        if (← known context.facts value).isSome then
          return back (← fromLeft left right (hole value) none)
      if let .unknown value := other then
        if (← known context.facts value).isSome then
          return back (← fromRight left right (hole value) none)
      if ← same left.whole right.whole then return back (sort.refl left.whole)
      if sort.type.isConstOf ``Bool then
        if let some alike ← testInOneWay? left.whole then
          return back (← fromLeft left right (hole left.whole) (some alike))
        if let some alike ← testInOneWay? right.whole then
          return back (← fromRight left right (hole right.whole) (some alike))
      apart left.whole right.whole

/-- The value to which a side comes by computing, by laws and by what is known, with the proof that
the side is that. There is none where the side goes on in several ways. -/
def whole? : (fuel : Nat) → (sort : Sorted) → (side : Side) → (context : Context') →
    KernelM (Option (Expr × Expr))
  | 0, _, _, _ => return none
  | fuel + 1, sort, side, context => do
    let come ← side.come (← far fuel side.toStand context)
    let made := come.side.whole
    let found ← match come.reached with
      | .done | .unknown _ => pure (made, sort.refl made)
      | .stop hole (some (is, proof)) =>
        let (after, step) := (← come.side.along sort hole) is proof
        let some (value, rest) ← whole? fuel sort after context | return none
        pure (value, sort.trans made after.whole value step rest)
      | _ => return none
    return some (found.1, come.back sort side.whole found.1 true found.2)

/-- How far a computation comes. A loop that passes nothing on, and of which each round only gives a
value, has a law: it gives the values. -/
def far : (fuel : Nat) → (stand : Stand) → (context : Context') → KernelM (Reached × Stand)
  | 0, stand, _ => throwError "a computation that waits for too many values: {stand.term}"
  | fuel + 1, stand, context => do
    let (come, stand) ← reached (proverAt fuel context) context.statics deepest stand
    let .loop := come | return (come, stand)
    let loop ← loopOf stand.term
    unless (← formOf loop.start).1.places.isEmpty do return (come, stand)
    let law? ← withVariable `round (.app (.const ``Fin []) loop.count) fun round => do
      let there := mkApp2 loop.round round loop.start
      let some (value, is) ← whole? fuel (← sorted (← inferType there)) (.of there.headBeta) context
        | return none
      unless value.isAppOf ``PFunctor.FreeM.pure do return none
      let .app (.app _ state) item ← computed value.appArg! | return none
      unless ← same state loop.start do return none
      return some (← mkLambdaFVars #[round] item, ← mkLambdaFVars #[round] is)
    let some (item, only) := law? | return (come, stand)
    let proof := mkAppN (.const ``Demonstrandum.rounds_values []) ((← processOf stand.term) ++
      #[loop.state, loop.count, stand.term.getArg! 4, loop.round, loop.start, item, only])
    let some (_, _, is) := (← inferType proof).eq? | return (come, stand)
    let hole ← holeOf stand.term
    let some stand ← stand.by? hole (is, proof) | return (.stop hole (some (is, proof)), stand)
    far fuel stand context

/-- What a law can ask for at this place of the proof. -/
def proverAt : (fuel : Nat) → (context : Context') → Prover
  | 0, _ =>
    { equal := fun _ one other => apart one other, read := fun _ _ _ => return none
      value := fun _ => return none, known := fun _ => return none, isCalled := fun _ => false }
  | fuel + 1, context =>
    { equal := fun type one other => equal fuel type (.of one) (.of other) context
      read := fun carrier types values => areAt fuel .read carrier types values context
      value := fun term => do
        return (← whole? fuel (← sorted (← inferType term)) (.of term) context).map (·.1)
      known := knownAt context.facts
      isCalled := fun id => context.sames.any fun same =>
        same.one == .fvar id || same.other == .fvar id }

/-- What values of the datum are at types, one after the other, with the proof of what is said of
them. -/
def areAt : (fuel : Nat) → (saying : Saying) → (carrier types values : Expr) →
    (context : Context') → KernelM (Option (Expr × Expr))
  | 0, _, _, _, _, _ => return none
  | fuel + 1, saying, carrier, types, values, context => do
    let types ← computed types
    let values ← computed values
    match types.getAppFnArgs, values.getAppFnArgs with
    | (``List.nil, _), (``List.nil, _) =>
      let one := match saying with
        | .read => mkApp3 (.const ``Demonstrandum.decodeAll []) carrier types values
        | .written => values
      return some (.const ``Unit.unit [], ← mkEqRefl one)
    | (``List.cons, #[_, type, types]), (``List.cons, #[_, value, values]) =>
      let some (first, one) ← isAt fuel saying carrier type value context | return none
      let some (others, rest) ← areAt fuel saying carrier types values context | return none
      return some (mkApp4 (.const ``Prod.mk [.zero, .zero])
          (mkApp2 (.const ``Demonstrandum.El []) carrier type)
          (mkApp2 (.const ``Demonstrandum.ElAll []) carrier types) first others,
        mkAppN (.const saying.lawOfList [])
          #[carrier, type, types, value, values, first, others, one, rest])
    | _, _ => return none

/-- What a value of the datum is at a type, with the proof of what is said of it. Where the kernel
does not compute the length of a sequence, or of one in it, this goes by the law of a sequence that
is given by its items. Any other value is read by computing. -/
def isAt : (fuel : Nat) → (saying : Saying) → (carrier type value : Expr) →
    (context : Context') → KernelM (Option (Expr × Expr))
  | 0, _, _, _, _, _ => return none
  | fuel + 1, saying, carrier, type, value, context => do
    let type ← computed type
    if let some position ← positionAt? type value then
      return some (position, ← match saying with
        | .read => mkAppM ``decode_position #[carrier, position]
        | .written => mkEqRefl value)
    if ← hasOpen fuel type <||> givesOpen fuel value then
      let made ← computed value
      match type.getAppFnArgs, made.getAppFnArgs with
      | (``Quod.Datum.GroundTy.tuple, #[types]), (``Demonstrandum.Val.tuple, #[_, values]) =>
        let some (found, proof) ← areAt fuel saying carrier types values context | return none
        if let .read := saying then return some (found, proof)
        let other := mkApp3 (.const ``Demonstrandum.encodeAll []) carrier types found
        let sort ← sorted (← inferType value)
        return some (found, ← sort.congr (← inferType values) values other made.appFn! proof)
      | (``Quod.Datum.GroundTy.sequence, #[length, item]),
          (``Demonstrandum.Val.sequence, #[_, array]) =>
        if let some (count, _, items) ← itemsOf? 40 array <||> listed? array then
          let some same ← numbers? length count | return none
          let there := mkApp4 (.const ``Fin.cast []) length count same
          let back := mkApp4 (.const ``Fin.cast []) count length (natural.symm length count same)
          -- The items are gone through where the number is known, and that is so of `0 * n` items.
          let counts := !(← isOpen count) && (← isOpen length)
          let at' (position : Expr) : Expr × Expr :=
            if counts then (.app item (back position), .app items position)
            else (.app item position, .app items (there position))
          let some (found, each) ← atPositions? (if counts then count else length)
              (fun position => mkApp2 (.const ``Demonstrandum.El []) carrier (at' position).1)
              (fun position => saying.of carrier (at' position).1 (at' position).2)
              fun position => isAt fuel saying carrier (at' position).1 (at' position).2 context
            | return none
          let along (function : Expr) : Expr :=
            if counts then .lam `position (.app (.const ``Fin []) length)
              (function.beta #[there (.bvar 0)]) .default
            else function
          return some (along found, mkAppN (.const saying.lawOfItems [])
            #[carrier, count, length, same, item, items, along found, along each])
      | _, _ => pure ()
    let read := mkApp3 (.const ``Demonstrandum.decode []) carrier type value
    let some (found, proof) ← whole? fuel (← sorted (← inferType read)) (.of read) context
      | return none
    let (``some, #[_, found]) := found.getAppFnArgs | return none
    if let .read := saying then return some (found, proof)
    let other := mkApp3 (.const ``Demonstrandum.encode []) carrier type found
    let sort ← sorted (← inferType value)
    if ← same value other then return some (found, sort.refl value)
    -- A handle could have its naturals written in another way.
    try return some (found, ← equal fuel sort.type (.of value) (.of other) context)
    catch _ => return none

/-- What stands in a place for a value, with the step from the value to that. -/
def stands? : (fuel : Nat) → (place : Place) → (index : Nat) → (value : Expr) →
    (context : Context') → KernelM (Option (Expr × Array Step))
  | 0, _, _, _, _ => return none
  | fuel + 1, place, index, value, context => do
    let some type := place.ground? | return some (value, #[])
    let some (given, proof) ← isAt fuel .written place.type.appArg! type value context
      | return none
    return some (given,
      #[{ index, type := place.type, one := value, other := place.written given, proof }])

/-- The proof that what stands around two computed values is the same: their constructor is one, and
the fields are compared. `fixed` are the types, as functions of the value, that are to be as they
are when a part of the value is another: those of what is given after it. Where such a type changes
with a field, the fields of that field are compared. -/
def fields : (fuel : Nat) → (sort : Sorted) → (around : Expr → Expr) →
    (fixed : List (Expr → Expr)) → (one other : Expr) → (context : Context') → KernelM Expr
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
    (make count count' one other : Expr) → (context : Context') → KernelM Expr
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
and so are the items, which are read off the end of a round. A value of the datum stands at its
type, where one is found and the value is read at it. A value in an item that the round alone gives
is known after the loops too, but where two ends of a round give two of them. -/
def loops : (fuel : Nat) → (sort : Sorted) → (left right : Side) → (context : Context') →
    KernelM Expr
  | 0, _, left, right, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, context => do
    try loopsWith fuel sort left right true context catch problem =>
      unless problem.toMessageData.hasTag (· == `unlike) do throw problem
      loopsWith fuel sort left right false context

/-- The proof for two loops, where a value in an item that a round alone gives is known after them
too, or is not. -/
def loopsWith : (fuel : Nat) → (sort : Sorted) → (left right : Side) → (stays : Bool) →
    (context : Context') → KernelM Expr
  | 0, _, left, right, _, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, stays, context => withVariable `done natural.type fun done => do
    let one ← loopOf left.term
    let other ← loopOf right.term
    let some count ← numbers? one.count other.count
      | throwError "two loops have {one.count} and {other.count} rounds"
    -- The names in the state of a text have types. The state of code is the tuple of their values,
    -- or the value of the one name. That one is a tuple where the type is one, of as many parts.
    let names? (loop : Loop) : KernelM (Option (Array (Expr × Expr))) :=
      typedNames? (proverAt fuel context) loop done
    let types (names : Array (Expr × Expr)) : Expr := typeList (names.map (·.2))
    let typeOfCode (names : Array (Expr × Expr)) (code : Loop) : KernelM Expr := do
      if let #[(_, type)] := names then
        if (← partsOf? type) == (← partsOf? code.start) then return type
      return .app (.const ``Quod.Datum.GroundTy.tuple []) (types names)
    let (type?, type'?) ← match ← names? one, ← names? other with
      | some names, none => pure (some (types names), some (← typeOfCode names other))
      | none, some names => pure (some (← typeOfCode names one), some (types names))
      | _, _ => pure (none, none)
    let (state, values) ← formOf one.start type?
    let (state', values') ← formOf other.start type'?
    unless state.places.size = state'.places.size do
      throwError "the states of two loops have {state.places.size} and {state'.places.size} values"
    -- Two loops begin with equal values, and the right one is brought to the left one.
    let alike : Array (Array Step) ← (values.zip values').mapIdxM fun index (one, other) => do
      if ← same one other then return #[]
      let type := state.places[index]!.type
      let proof ← equal fuel type (.of other) (.of one) context
      return #[{ index, type, one := other, other := one, proof }]
    -- What stands for the values before the first round.
    let zero := mkRawNatLit 0
    let places := state.places.map (·.replace done zero)
    let first ← values.mapIdxM fun index value => do
      let some first ← stands? fuel places[index]! index value context
        | throwError "a loop does not begin with a value of the type {places[index]!.ground?}"
      return first
    let start := packed (places.map (·.given)) (first.map (·.1))
    let begins (loop : Loop) (state : Form) (values : Array Expr) (alike : Array Step) :
        KernelM Expr := do
      return (← (← sorted loop.state).after state.at values (alike ++ first.flatMap (·.2))).2
    let items ← IO.mkRef none
    -- What the items are made of is known at the end of a round, so variables stand for it.
    let rounds := Expr.app (.const ``Fin []) one.count
    let form (given item : Expr) : Expr :=
      .forallE `round rounds (.forallE `given (.app given (.bvar 0)) item .default) .default
    withVariable `W (.forallE `round rounds (.sort (.succ .zero)) .default) fun given => do
    withVariable `item (form given one.item) fun item => do
    withVariable `item' (form given other.item) fun item' => do
      let law := mkAppN (.const ``Demonstrandum.loops_alike []) ((← processOf left.term) ++
        #[one.state, other.state, one.item, other.item, sort.type.appArg!,
          ← mkLambdaFVars #[done] (packedType state.given), one.count, other.count, given, count,
          ← mkLambdaFVars #[done] state.function, ← mkLambdaFVars #[done] state'.function, item,
          item', one.round, other.round, ← left.around, ← right.around])
      let premise (type : Expr) : KernelM (Expr × Expr) := do
        let .forallE _ premise rest _ := type | throwError "the law of two loops: {type}"
        return (premise, rest)
      let (leaves, rest) ← premise (← inferType law)
      let (leaves', rest) ← premise rest
      let (step, rest) ← premise rest
      let step ← withVariables 6 step fun unknowns => do
        let #[round, _, _, next, next', agree] := unknowns
          | throwError "the law of two loops: {step}"
        let ending : Ending :=
          { stays, round, next, next', agree, done, state, state', type?, type'?, items }
        let some (type, one, other) := (step.getForallBody.instantiateRev unknowns).eq?
          | throwError "the law of two loops: {step}"
        mkLambdaFVars unknowns (← equal fuel type (.of one.headBeta) (.of other.headBeta)
          { context with ends := ending :: context.ends })
      let some (types, form, form') ← items.get
        | throwError "no round of a loop comes to its end"
      let put (term : Expr) : Expr :=
        term.replaceFVars #[given, item, item'] #[types, form, form']
      let begun := #[one.start, other.start, start, ← begins one state values #[],
        ← begins other state' values' alike.flatten]
      let (after, _) ← premise
        (begun.foldl (fun rest given => rest.bindingBody!.instantiate1 given) (put rest))
      let after ← withVariables 2 after fun unknowns => do
        let some (type, one, other) := (after.getForallBody.instantiateRev unknowns).eq?
          | throwError "the law of two loops: {after}"
        mkLambdaFVars unknowns (← equal fuel type (.of one.headBeta) (.of other.headBeta) context)
      return mkAppN (put law)
        (#[put (← inFront sort leaves), put (← inFront sort leaves'), put step] ++ begun.push after)

/-- **The proof for two calls** of functions that do the same, by what is given of them (`Alike`).
They are at the same numbers, which are written in one way, and at the same values. What goes on
after them is compared at each thing that the two can give. Where they are not one call, there is
the reason and no proof. -/
def calls : (fuel : Nat) → (sort : Sorted) → (left right : Side) → (context : Context') →
    KernelM (Except Exception Expr)
  | 0, _, left, right, _ => apart left.whole right.whole
  | fuel + 1, sort, left, right, context => do
    let one ← attempt do
      let (first, values, call) ← callOf left.term
      let (second, values', call') ← callOf right.term
      let back := context.statics.back
      let some alike ← context.sames.findM? fun alike => do
          unless alike.other == call'.getAppFn do return false
          same (back call) (alike.one.beta #[back first, back values])
        | -- Where the right side stood at a call of the same function, what was found there is the
          -- reason.
          if let some problem := context.problem? then throw problem
          throwError "the two sides call functions of which nothing is given"
      let numbers := (← (plainly (proverAt fuel context).value deepest first).run false).1
      let list ← inferType first
      let isFirst ← equal fuel list (.of first) (.of numbers) context
      let isSecond ← equal fuel list (.of second) (.of numbers) context
      let types := (alike.of 4).beta #[numbers]
      let carrier := (← inferType values).appArg!.appArg!
      let some (read, isRead) ← areAt fuel .written carrier types values context
        | throwError "a function is called at values of other types"
      let isSame ← equal fuel (← inferType values) (.of values') (.of values) context
      return (alike, #[numbers, first, second, natural.refl (alike.of 3), isFirst, isSecond, values,
        values', read, isRead, isSame, left.term, ← mkEqRefl left.term])
    let (alike, given) ← match one with
      | .ok one => pure one
      | .error problem => return .error problem
    let law := mkAppN (.const ``Alike.calls []) <|
      (alike.statement.getAppArgs.extract 0 3).push sort.type.appArg! ++
        alike.statement.getAppArgs.extract 3 11 ++ #[alike.proof, ← left.around, ← right.around]
    let premise (type : Expr) : KernelM (Expr × Expr) := do
      let .forallE _ premise rest _ := type | throwError "the law of two calls: {type}"
      return (premise, rest)
    let (leaves, rest) ← premise (← inferType law)
    let (leaves', _) ← premise rest
    let law := mkAppN law (#[← inFront sort leaves, ← inFront sort leaves'] ++ given)
    let (agree, _) ← premise (← inferType law)
    let .forallE name answer agree _ := agree | throwError "the law of two calls: {agree}"
    let context := { context with problem? := none }
    return .ok <| .app law (← withVariable name answer fun value => do
      let some (type, one, other) := (agree.instantiate1 value).eq?
        | throwError "the law of two calls: {agree}"
      mkLambdaFVars #[value] (← equal fuel type (.of one.headBeta) (.of other.headBeta) context))

/-- What stands in one place for the values of the two sides there, in the state after a round or in
its item. They are equal, and the left one is brought to the right one. Of an item what the round
alone gives is known. -/
def met : (fuel : Nat) → (ending : Ending) → (isItem : Bool) → (index : Nat) → (place : Place) →
    (value value' : Expr) → (context : Context') → KernelM Met
  | 0, _, _, _, _, value, value', _ => apart value value'
  | fuel + 1, ending, isItem, index, place, value, value', context => do
    let found? ← stands? fuel place index value context
    let found'? ← stands? fuel place index value' context
    let (place, (one, steps), (other, steps')) ← match found?, found'? with
      | some found, some found' => pure (place, found, found')
      | _, _ =>
        unless isItem do throwError "a round of a loop ends with a value of another type"
        pure ({ place with ground? := none }, (value, #[]), (value', #[]))
    let known? := if isItem && (← ending.isKnown other) then some other else none
    let met : Met :=
      { place := { place with known? }, steps, steps'
        given := if known?.isSome then .const ``Unit.unit [] else other }
    if ← same one other then return met
    let proof ← equal fuel place.given (.of one) (.of other) context
    let step : Step := { index, type := place.given, one, other, proof, put := place.written }
    return { met with steps := steps.push step }

/-- **The proof at the end of a round**: what follows agrees at states and items that are two forms
of the same values. -/
def ended : (fuel : Nat) → (ending : Ending) → (pair pair' : Expr) → (context : Context') →
    KernelM Expr
  | 0, _, pair, pair', _ => apart pair pair'
  | fuel + 1, ending, pair, pair', context => do
    let (.app (.app make state) item, .app (.app make' state') item') :=
        (← computed pair, ← computed pair') | apart pair pair'
    let (form, values) ← formOf state ending.type?
    let (form', values') ← formOf state' ending.type'?
    unless (← form.same ending.state) && (← form'.same ending.state') do
      throwError "a round of a loop ends in a state of another form than it began in"
    -- What stands for the values has the types of the next round.
    let next := mkNatSucc (mkApp2 (.const ``Fin.val []) (← inferType ending.round).appArg!
      ending.round)
    let before := ending.state.places.map (·.replace ending.done next)
    let states := before.size
    let (one, given) ← formOf item (infers := true)
    let (other, given') ← formOf item' (infers := true)
    let (one, other, given, given') ← together one other given given'
    let ofItem ← (one.places.zip other.places).mapM fun (place, its) => do
      unless ← same place.type its.type do throwError "the values in two rounds are of two types"
      return { place with ground? := place.ground? <|> its.ground? }
    let pairs := (values ++ given).zip (values' ++ given')
    let found ← ((before ++ ofItem).zip pairs).mapIdxM fun index (place, value, value') =>
      met fuel ending (states ≤ index) index place value value' context
    let places := found.map (·.place)
    let one : Form := { one with places := places.extract states places.size }
    let other : Form := { other with places := one.places }
    let made (term : Expr) : KernelM Expr := mkLambdaFVars #[ending.round] term
    let items := (← made (packedType one.given), ← made one.function, ← made other.function)
    match ← ending.items.get with
    | none => ending.items.set (some items)
    | some (types, first, first') =>
      unless (← same types items.1) && (← same first items.2.1) && (← same first' items.2.2) do
        throwError .tagged `unlike m!"the rounds of a loop end with items of two forms"
    -- What follows a side, at so many values.
    let following (next make : Expr) (state item : Form) (values : Array Expr) : Expr :=
      .app next (mkApp2 make (state.at (values.extract 0 states))
        (item.at (values.extract states values.size)))
    let sort ← sorted (← inferType (.app ending.next pair))
    let (now, before) ← sort.after (following ending.next make form one) (values ++ given)
      (found.flatMap (·.steps))
    let (now', after) ← sort.after (following ending.next' make' form' other) (values' ++ given')
      (found.flatMap (·.steps'))
    let together (first last : Nat) : Expr :=
      packed ((places.map (·.given)).extract first last) ((found.map (·.given)).extract first last)
    let agree := mkApp2 ending.agree (together 0 states) (together states places.size)
    let left := following ending.next make form one
    let right := following ending.next' make' form' other
    let first := left (values ++ given)
    let last := right (values' ++ given')
    return sort.trans first (left now) last before
      (sort.trans (left now) (right now') last agree (sort.symm last (right now') after))

end

/-! ## Tactics -/

/-- The value to which a computation comes by computing and by laws, with the proof that it does. -/
def comesTo? (computation : Expr) : KernelM (Option (Expr × Expr)) :=
  withGiven computation fun computation context => do
    let sort ← sorted (← inferType computation)
    let found ← whole? deepest sort (.of computation) context
    let back := context.statics.back
    return found.map fun (value, proof) => (back value, back proof)

/-- Gives the main goal this proof of what it says. -/
def closed (proof : (statement : Expr) → KernelM Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    withLCtx (← instantiateLCtxMVars (← getLCtx)) (← getLocalInstances) do
      goal.assign (← (proof (← instantiateMVars (← goal.getType))).make)
  replaceMainGoal []

/-- Closes an equation of two computations. The kernel computes both sides, and where one stops the
proof goes on by what is met there. -/
elab "kernel_cases" : tactic => closed fun statement =>
  withGiven statement fun statement context => do
    let some (type, left, right) := statement.eq?
      | throwError "kernel_cases: the goal is no equation"
    return context.statics.back (← equal deepest type (.of left) (.of right) context)

/-- Proves a statement that the kernel decides. Variables may stand in it. -/
elab "kernel_decides" : tactic => closed fun statement => do
  let some proof ← decided? statement (← synthInstance (mkApp (.const ``Decidable []) statement))
    | throwError "kernel_decides: the kernel does not find that{indentExpr statement}"
  return proof

/-- Gives what there is, where the goal says that there is something to which a computation comes
(`∃ x, computation = f x ∧ …`): what `value` finds, with a proof that the computation comes to it.
What the goal says of it besides is the goal after it. -/
def give (value : (computation : Expr) → KernelM (Expr × Expr)) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := (← unfoldDefinition? target).getD target
    let (``Exists, #[type, property]) := target.getAppFnArgs
      | throwError "the goal does not say that there is something"
    let .lam _ _ body _ := property | throwError "nothing says what there is"
    let (``And, #[found, _]) := body.getAppFnArgs | throwError "nothing says what there is"
    let some (_, computation, _) := found.eq? | throwError "nothing says what there is"
    let (there, proof) ← (value computation).make
    let (``And, #[found, rest]) := (property.beta #[there]).getAppFnArgs | unreachable!
    let next ← mkFreshExprSyntheticOpaqueMVar rest
    goal.assign <| mkApp4 (.const ``Exists.intro [← (leveled type).make]) type property there <|
      mkApp4 (.const ``And.intro []) found rest proof next
    replaceMainGoal [next.mvarId!]

end

end DemonstrandumTests.KernelCases
