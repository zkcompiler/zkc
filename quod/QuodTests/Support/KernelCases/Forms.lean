module

public import QuodTests.Support.KernelCases.Computed
public meta import QuodTests.Support.KernelCases.Computed

/-!
A term as a function of the values in it that can be others: the state of a loop, or an item that a
round of it gives.
-/

namespace QuodTests.KernelCases

open Lean Meta

public meta section

/-- A term as a function of the values in it that can be others. -/
structure Form where
  types : Array Expr
  /-- The term, over bound variables of these types. -/
  term : Expr

/-- A term with a variable in the place of each value in it that can be another one, which `stays`
does not find to be known. The variables are collected, each with its type and the value. -/
def opened (stays : Expr → MetaM Bool) :
    (fuel : Nat) → (term : Expr) → StateT (Array (Expr × Expr × Expr)) MetaM Expr
  | 0, term => return term
  | fuel + 1, term => do
    let leaf (type value : Expr) : StateT (Array (Expr × Expr × Expr)) MetaM Expr := do
      if ← stays value then return value
      let id ← mkFreshFVarId
      modify (·.push (.fvar id, type, value))
      return .fvar id
    let whole ← computed term
    let head := whole.getAppFn
    let arguments := whole.getAppArgs
    match head with
    | .const ``List.nil _ | .const ``PUnit.unit _ => return whole
    | .const ``List.cons _ | .const ``Prod.mk _ =>
      let place := arguments.size - 2
      let first ← opened stays fuel arguments[place]!
      let second ← opened stays fuel arguments[place + 1]!
      return mkAppN head ((arguments.set! place first).set! (place + 1) second)
    | .const `Demonstrandum.Val.tuple _ =>
      return mkAppN head #[arguments[0]!, ← opened stays fuel arguments[1]!]
    | .const `Demonstrandum.Val.bool _ =>
      return mkAppN head #[arguments[0]!, ← leaf (.const ``Bool []) arguments[1]!]
    | .const `Demonstrandum.Val.nat _ =>
      return mkAppN head #[arguments[0]!, ← leaf (.const ``Nat []) arguments[1]!]
    | .const `Demonstrandum.Val.primitive _ =>
      let #[carrier, key, value] := arguments | return whole
      return mkAppN head #[carrier, key, ← leaf (mkApp carrier key).headBeta value]
    | .const ``Quod.Datum.Key.mk _ => return whole
    | _ => leaf (← inferType term) term

/-- The form of a term, with the values in it that are not known. -/
def formOf (term : Expr) (stays : Expr → MetaM Bool := fun _ => return false) :
    MetaM (Form × Array Expr) := do
  let (term, leaves) ← (opened stays deepest term).run #[]
  return (⟨leaves.map (·.2.1), term.abstract (leaves.map (·.1))⟩, leaves.map (·.2.2))

/-- The term of this form with these values. -/
def Form.at (form : Form) (values : Array Expr) : Expr := form.term.instantiateRev values

/-- Whether two forms are one. -/
def Form.same (form other : Form) : MetaM Bool := do
  let closed (form : Form) : Expr :=
    form.types.foldr (fun type term => .lam `value type term .default) form.term
  return form.types.size = other.types.size && (← KernelCases.same (closed form) (closed other))

/-- The form as one of more values, where each of its own stands at this place among them. -/
def Form.among (form : Form) (types : Array Expr) (places : Array Nat) : Form :=
  ⟨types, form.term.instantiateRev (places.map fun place => .bvar (types.size - 1 - place))⟩

/-- Those of some values that are not one, each with its type, and the place of each value among
them. -/
def distinct (values : Array (Expr × Expr)) : MetaM (Array (Expr × Expr) × Array Nat) :=
  values.foldlM (init := (#[], #[])) fun (found, places) (type, value) => do
    match ← (List.range found.size).findM? (KernelCases.same found[·]!.2 value) with
    | some place => return (found, places.push place)
    | none => return (found.push (type, value), places.push found.size)

/-- Two forms of the same values, from two that have values of their own, and what the values are on
each side. They are paired in order. Where one form has more than the other, a value that stands in
a form twice is taken once. Where one still has more, those are paired that compute to one, and any
other is a value of both, which one form does not mention. -/
def together (one other : Form) (ours theirs : Array Expr) :
    MetaM (Form × Form × Array Expr × Array Expr) := do
  if ours.size = theirs.size then return (one, other, ours, theirs)
  let (ours, places) ← distinct (one.types.zip ours)
  let (theirs, places') ← distinct (other.types.zip theirs)
  let mut both := ours.map fun (type, value) => (type, value, value)
  let mut found := #[]
  for (type, value) in theirs do
    let place? ← if ours.size = theirs.size then pure (some found.size) else
      ((List.range ours.size).filter (!found.contains ·)).findM?
        fun place => KernelCases.same ours[place]!.2 value
    if let some place := place? then
      found := found.push place
      both := both.modify place fun (type, one, _) => (type, one, value)
    else
      found := found.push both.size
      both := both.push (type, value, value)
  let types := both.map (·.1)
  return (one.among types places, other.among types (places'.map (found[·]!)),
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

/-- The form as a function of its values together. -/
def Form.function (form : Form) : Expr :=
  let value (place : Nat) : Expr := .proj ``Prod 0 (place.repeat (.proj ``Prod 1) (.bvar 0))
  .lam `values (packedType form.types)
    (form.at ((Array.range form.types.size).map value)) .default

end

end QuodTests.KernelCases
