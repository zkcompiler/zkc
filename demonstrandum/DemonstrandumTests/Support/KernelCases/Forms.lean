module

public import DemonstrandumTests.Support.KernelCases.Stops
public meta import DemonstrandumTests.Support.KernelCases.Stops

/-!
A term as a function of the values in it that can be others: the state of a loop, or an item that a
round of it gives.

A value of the datum can stand at a type (`Place.ground?`). What stands for it is then a value of
that type, and the term has this one written. So a round is compared at values of their types alone.
At another value the code that reads it can end with a fault where the text goes on.
-/

namespace DemonstrandumTests.KernelCases

open Lean Meta

public meta section

/-! ## The type of a value of the datum -/

/-- A list of types as a term. -/
def typeList (types : Array Expr) : Expr :=
  let type := Expr.const ``Quod.Datum.GroundTy []
  types.foldr (mkApp3 (.const ``List.cons [.zero]) type) (.app (.const ``List.nil [.zero]) type)

/-- How many positions there are, where a number is one of them. -/
def amongPositions? (number : Expr) : KernelM (Option Expr) := do
  let position ← match ← computed number with
    | .app (.app (.const ``Fin.val _) _) position | .proj ``Fin 0 position => pure position
    | _ => return none
  let .app (.const ``Fin _) count ← computed (← inferType position) | return none
  return some count

mutual

/-- The type at which a value of the datum is written, where its constructors say it. -/
def typeOf? : (fuel : Nat) → (value : Expr) → KernelM (Option Expr)
  | 0, _ => return none
  | fuel + 1, value => do
    match (← computed value).getAppFnArgs with
    | (``Demonstrandum.Val.bool, _) => return some (.const ``Quod.Datum.GroundTy.bool [])
    | (``Demonstrandum.Val.bytes, _) => return some (.const ``Quod.Datum.GroundTy.bytes [])
    | (``Demonstrandum.Val.nat, #[_, number]) =>
      let some count ← amongPositions? number | return some (.const ``Quod.Datum.GroundTy.nat [])
      return some (.app (.const ``Quod.Datum.GroundTy.bounded []) count)
    | (``Demonstrandum.Val.primitive, #[_, key, _]) =>
      return some (.app (.const ``Quod.Datum.GroundTy.primitive []) key)
    | (``Demonstrandum.Val.handle, #[_, kind, naturals, types, _]) =>
      return some (mkApp3 (.const ``Quod.Datum.GroundTy.handle []) kind naturals types)
    | (``Demonstrandum.Val.tuple, #[_, values]) =>
      let some types ← typesOf? fuel values | return none
      return some (.app (.const ``Quod.Datum.GroundTy.tuple []) (typeList types))
    | (``Demonstrandum.Val.sequence, #[_, array]) =>
      let sequence := mkApp2 (.const ``Quod.Datum.GroundTy.sequence [])
      if let some (count, _, items) ← itemsOf? 40 array then
        let found? ← withVariable `position (.app (.const ``Fin []) count) fun position => do
          let some type ← typeOf? fuel (.app items position) | return none
          return some (sequence count (← mkLambdaFVars #[position] type))
        if found?.isSome then return found?
      let (``Array.mk, #[_, values]) := (← computed array).getAppFnArgs | return none
      let some types ← typesOf? fuel values | return none
      let some first := types[0]? | return none
      unless ← types.allM (same first) do return none
      let count := mkRawNatLit types.size
      return some (sequence count (.lam `position (.app (.const ``Fin []) count) first .default))
    | _ => return none

/-- The types of the values in a list. -/
def typesOf? : (fuel : Nat) → (values : Expr) → KernelM (Option (Array Expr))
  | 0, _ => return none
  | fuel + 1, values => do
    match (← computed values).getAppFnArgs with
    | (``List.nil, _) => return some #[]
    | (``List.cons, #[_, first, rest]) =>
      let some type ← typeOf? fuel first | return none
      let some types ← typesOf? fuel rest | return none
      return some (#[type] ++ types)
    | _ => return none

end

/-! ## Forms -/

/-- The place of a value in a form. -/
structure Place where
  /-- The type of the value. -/
  type : Expr
  /-- The type of the datum at which the value stands, where it does. -/
  ground? : Option Expr := none
  /-- What stands there for the value, where that is known outside of the place. -/
  known? : Option Expr := none
deriving Inhabited

/-- The type of what is given for the value: of what stands there, or of nothing where that is
known. -/
def Place.given (place : Place) : Expr :=
  if place.known?.isSome then .const ``Unit [] else
    match place.ground? with
    | some type => mkApp2 (.const ``Demonstrandum.El []) place.type.appArg! type
    | none => place.type

/-- The value for which this is given in a place. -/
def Place.written (place : Place) (inner : Expr) : Expr :=
  let inner := place.known?.getD inner
  match place.ground? with
  | some type => mkApp3 (.const ``Demonstrandum.encode []) place.type.appArg! type inner
  | none => inner

/-- The place with another term for a variable in its type. -/
def Place.replace (place : Place) (name term : Expr) : Place :=
  { place with ground? := place.ground?.map (·.replaceFVar name term) }

/-- A term as a function of the values in it that can be others. -/
structure Form where
  places : Array Place
  /-- The term, over bound variables for the values. -/
  term : Expr

/-- What `opened` finds: the variable for a value, its place, and the value. -/
structure Leaf where
  name : Expr
  place : Place
  value : Expr

/-- The constructors with which a term stands in its form. The parts are opened, or are the values:
the constructor of a truth value, of a number and of a value of a primitive type says the type. -/
def standing : List Name :=
  [``List.nil, ``List.cons, ``Prod.mk, ``PUnit.unit, ``Quod.Datum.Key.mk, ``Demonstrandum.Val.tuple,
    ``Demonstrandum.Val.bool, ``Demonstrandum.Val.nat, ``Demonstrandum.Val.primitive]

/-- A term with a variable in the place of each value in it that can be another one. The variables
are collected, each with its place and the value. `type?` is the type of the datum of which the term
is a value, or a list of such types for a list of values. In a pair of a name and a value it is the
type of the value. Where `infers` holds the type of a value of the datum is read off it if none is
given. -/
def opened (infers : Bool) :
    (fuel : Nat) → (type? : Option Expr) → (term : Expr) → StateT (Array Leaf) KernelM Expr
  | 0, _, term => return term
  | fuel + 1, type?, term => do
    let leaf (type value : Expr) (ground? : Option Expr := none) :
        StateT (Array Leaf) KernelM Expr := do
      let id ← mkFreshFVarId
      modify (·.push ⟨.fvar id, { type, ground? }, value⟩)
      return .fvar id
    let whole ← computed term
    let head := whole.getAppFn
    let arguments := whole.getAppArgs
    let type? ← type?.mapM fun type => computed type
    let type? ← if type?.isNone && infers then inferred? whole else pure type?
    -- A value of any other type stands at it, and so does a number of a type that has a bound.
    if let some type := type? then
      if !standing.any head.isConstOf || type.isAppOf ``Quod.Datum.GroundTy.bounded &&
          head.isConstOf ``Demonstrandum.Val.nat then
        return ← leaf (← computed (← inferType term)) whole type
    match head with
    | .const ``List.nil _ | .const ``PUnit.unit _ => return whole
    | .const ``List.cons _ | .const ``Prod.mk _ =>
      let place := arguments.size - 2
      let (one?, other?) := match type?.map (·.getAppFnArgs) with
        | some (``List.cons, #[_, one, others]) => (some one, some others)
        | _ => (none, type?)
      let first ← opened infers fuel one? arguments[place]!
      let second ← opened infers fuel other? arguments[place + 1]!
      return mkAppN head ((arguments.set! place first).set! (place + 1) second)
    | .const ``Demonstrandum.Val.tuple _ =>
      let types? := type?.bind fun type =>
        if type.isAppOfArity ``Quod.Datum.GroundTy.tuple 1 then some type.appArg! else none
      return mkAppN head #[arguments[0]!, ← opened infers fuel types? arguments[1]!]
    | .const ``Demonstrandum.Val.bool _ =>
      return mkAppN head #[arguments[0]!, ← leaf (.const ``Bool []) arguments[1]!]
    | .const ``Demonstrandum.Val.nat _ =>
      return mkAppN head #[arguments[0]!, ← leaf (.const ``Nat []) arguments[1]!]
    | .const ``Demonstrandum.Val.primitive _ =>
      let #[carrier, key, value] := arguments | return whole
      return mkAppN head #[carrier, key, ← leaf (mkApp carrier key).headBeta value]
    | .const ``Quod.Datum.Key.mk _ => return whole
    | _ => leaf (← inferType term) term
where
  /-- The type of such a value, read off it and written in one way. -/
  inferred? (value : Expr) : KernelM (Option Expr) := do
    unless [``Demonstrandum.Val.sequence, ``Demonstrandum.Val.nat, ``Demonstrandum.Val.bytes,
      ``Demonstrandum.Val.handle].any value.isAppOf do return none
    let some type ← typeOf? deepest value | return none
    return some (← (plainly (fun _ => return none) deepest type).run false).1

/-- The form of a term, with the values in it that are not known. -/
def formOf (term : Expr) (type? : Option Expr := none) (infers : Bool := false) :
    KernelM (Form × Array Expr) := do
  let (term, leaves) ← (opened infers deepest type? term).run #[]
  return (⟨leaves.map (·.place), term.abstract (leaves.map (·.name))⟩, leaves.map (·.value))

/-- The term of this form with these values. -/
def Form.at (form : Form) (values : Array Expr) : Expr := form.term.instantiateRev values

/-- Whether two forms are one, whatever the types are at which their values stand. -/
def Form.same (form other : Form) : KernelM Bool := do
  let closed (form : Form) : Expr :=
    form.places.foldr (fun place term => .lam `value place.type term .default) form.term
  return form.places.size = other.places.size && (← KernelCases.same (closed form) (closed other))

/-- The form as one of more values, where each of its own stands at this place among them. -/
def Form.among (form : Form) (places : Array Place) (among : Array Nat) : Form :=
  ⟨places, form.term.instantiateRev (among.map fun place => .bvar (places.size - 1 - place))⟩

/-- Those of some values that are not one, each with its place, and which of them each value is. -/
def distinct (values : Array (Place × Expr)) : KernelM (Array (Place × Expr) × Array Nat) :=
  values.foldlM (init := (#[], #[])) fun (found, among) (place, value) => do
    match ← (List.range found.size).findM? (KernelCases.same found[·]!.2 value) with
    | some which => return (found, among.push which)
    | none => return (found.push (place, value), among.push found.size)

/-- Two forms of the same values, from two that have values of their own, and what the values are on
each side. They are paired in order. Where one form has more than the other, a value that stands in
a form twice is taken once. Where one still has more, two are paired that compute to one, or else
the first two that stand at one type. Any other is a value of both, which one form does not mention:
so is what the rounds of a loop in a definition say, which is nothing. -/
def together (one other : Form) (ours theirs : Array Expr) :
    KernelM (Form × Form × Array Expr × Array Expr) := do
  if ours.size = theirs.size then return (one, other, ours, theirs)
  let (ours, among) ← distinct (one.places.zip ours)
  let (theirs, among') ← distinct (other.places.zip theirs)
  let mut both := ours.map fun (place, value) => (place, value, value)
  let mut found := #[]
  for (place, value) in theirs do
    let which? ← if ours.size = theirs.size then pure (some found.size) else do
      let free := (List.range ours.size).filter (!found.contains ·)
      if let some which ← free.findM? fun which => KernelCases.same ours[which]!.2 value then
        pure (some which)
      else free.findM? fun which => do
        let there := ours[which]!.1
        return there.ground?.isSome && (← KernelCases.same there.given place.given)
    if let some which := which? then
      found := found.push which
      both := both.modify which fun (place, one, _) => (place, one, value)
    else
      found := found.push both.size
      both := both.push (place, value, value)
  let places := both.map (·.1)
  return (one.among places among, other.among places (among'.map (found[·]!)),
    both.map (·.2.1), both.map (·.2.2))

/-- The type of two values together. -/
def pairType (one other : Expr) : Expr := mkApp2 (.const ``Prod [.zero, .zero]) one other

/-- The type of a value of each of these types together. -/
def packedType (types : Array Expr) : Expr := types.foldr pairType (.const ``Unit [])

/-- Values of these types together. -/
def packed (types values : Array Expr) : Expr :=
  (types.zip values).zipIdx.foldr (init := .const ``Unit.unit [])
    fun ((type, value), place) rest =>
      mkApp4 (.const ``Prod.mk [.zero, .zero]) type
        (packedType (types.extract (place + 1) types.size)) value rest

/-- The types of what stands in the places. -/
def Form.given (form : Form) : Array Expr := form.places.map (·.given)

/-- The form as a function of what stands in its places together. -/
def Form.function (form : Form) : Expr :=
  let value (index : Nat) : Expr := .proj ``Prod 0 (index.repeat (.proj ``Prod 1) (.bvar 0))
  .lam `values (packedType form.given)
    (form.at (form.places.mapIdx fun index place => place.written (value index))) .default

end

end DemonstrandumTests.KernelCases
