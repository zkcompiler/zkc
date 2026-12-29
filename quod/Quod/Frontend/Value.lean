module

public import Quod.Frontend.Site

/-!
# Values in a text

An expression is computed from its operands, left to right, each in a statement of its own. The
name of a value makes no statement.

- A function of a unit and a definition of the file are called by name. `==` compares data. `and`,
  `or` and `if` compute the operand or the branch that decides and no other. `not` is a choice
  between the two truth values.
- `+`, `-`, `*` and `^` stand for the functions that the units in use give them, and the types of
  the two operands say which. The function is applied as it is by its name.
- A static natural stands for a value of the type `nat`, and a string for its bytes.
- `xs[i]` at the index `i` of a loop around reads the item that the round is given. `xs[e]` at
  another expression of static naturals is the item there, where the length is known to be above
  it.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- One more value computed with no operation. -/
def Site.compute (site : Site) (position : Position) (type : Ty) (value : Expression) : Elab Nat :=
  site.make position (.compute type value)

/-- Refuse a type that a declaration with this signature does not take as its one type. The
position is that of what has the type. -/
def Site.takes (site : Site) (signature : StaticSignature) (position : Position) (type : Ty) :
    Elab Unit :=
  static fun _ => site.environment.takes signature [position] [type]

/-- The empty tuple. -/
def Site.unit (site : Site) (position : Position) : Elab Nat :=
  site.compute position (.tuple []) (.tuple [])

/-- A tuple of values. -/
def Site.tuple (site : Site) (position : Position) (levels : List Nat) : Elab Nat := do
  site.compute position (.tuple (← typesAt levels)) (.tuple (← placesOf levels))

/-- A part of a value. -/
def Site.part (site : Site) (position : Position) (level part : Nat) : Elab Nat := do
  match ← typeAt level with
  | .tuple types =>
    match types[part]? with
    | some type => site.compute position type (.project (← placeOf level) part)
    | none => reject position (.parts types.length)
  | _ => reject position .tuple

/-- The value that a name stands for: a statement for each part that is taken. -/
def Site.follow (site : Site) (position : Position) : List Nat → (level : Nat) → Elab Nat
  | [], level => return level
  | part :: rest, level => do site.follow position rest (← site.part position level part)

/-- The value of a name. -/
def Site.named (site : Site) (name : Name) : Elab Nat := do
  let binding ← lookup name
  site.mayRead name.position binding
  site.follow name.position binding.path binding.level

/-- A body of its own over the values in scope: an arm of a choice. What `value` computes stands
in it, and the scope is as it was. -/
def arm (value : Elab Nat) : Elab (Ty × Body) := do
  let before ← get
  set { before with statements := [] }
  let level ← value
  let type ← typeAt level
  let body := Body.mk (← get).statements.reverse (← placeOf level)
  modify fun state => { state with statements := before.statements, context := before.context }
  return (type, body)

/-- The body that gives the value at a place and computes nothing. -/
def same (place : Nat) : Body := .mk [] place

/-- The body that gives a truth value. -/
def truth (value : Bool) : Body := .mk [.compute .bool (.boolean value)] 0

/-- Whether arguments have the types of parameters. The first that has another is refused at its
place. -/
def matched : List Exp → List Nat → List Ty → Elab Unit
  | argument :: arguments, level :: levels, type :: types => do
    if (← typeAt level) ≠ type then reject argument.position .argument
    matched arguments levels types
  | _, _, _ => return ()

/-- The place of a name, and the number of arguments that it takes. -/
def counted (name : Name) (arguments : List Exp) (types : List Ty) : Elab Unit := do
  if arguments.length ≠ types.length then reject name.position (.arguments types.length)

/-- A definition of the file at arguments that are computed: its slot, the static arguments, the
levels of the arguments and the type of the result. -/
def callee (name : Name) (found : Definition) (statics arguments : List Exp)
    (values : Elab (List Nat)) : Elab (Nat × List Size × List Nat × Ty) := do
  let signature := found.signature
  if statics.length ≠ signature.naturals then reject name.position (.statics signature.naturals)
  let sizes ← static (sizesOf · statics)
  let types ← typesOfUse name.position ⟨sizes, []⟩ signature.parameters
  let result ← typeOfUse name.position ⟨sizes, []⟩ signature.result
  counted name arguments types
  let levels ← values
  matched arguments levels types
  return (← slotOf found, sizes, levels, result)

/-- A name applied to values that are computed: a definition of the file, or a function that a
unit declares. -/
def Site.apply (site : Site) (name : Name) (statics arguments : List Exp)
    (values : Elab (List Nat)) : Elab Nat := do
  match site.environment.definitions.find? (·.name = name.key) with
  | some found =>
    let (slot, sizes, levels, type) ← callee name found statics arguments values
    site.make name.position (.call type slot sizes (← placesOf levels))
  | none =>
    match site.environment.vocabulary.functionInScope? name.key with
    | none => reject name.position (.unknown .function)
    | some found =>
      if found.statementOnly then reject name.position .statementsAlone
      let given ← static (staticsOf site.environment · name.position found.statics statics)
      let types ← typesOfUse name.position given found.parameters
      let result ← typeOfUse name.position given found.result
      counted name arguments types
      let levels ← values
      matched arguments levels types
      site.compute name.position result (.function name.key given (← placesOf levels))

/-- The item of a sequence at an index made of static naturals. -/
def Site.item (site : Site) (place : Position) (level : Nat) (index : Exp) : Elab Nat := do
  match ← typeAt level with
  | .sequence item length =>
    let position ← static (sizeOf · index)
    -- The items after it: the length without the items up to it.
    let some after := settle (← get).scope.rounds length (position.add (.literal 1))
      | reject index.position .below
    if (position.add after).add (.literal 1) ≠ length then reject index.position .below
    site.takes Core.sequenceGet.statics place item
    site.compute place (← typeOfItem index.position position after item)
      (.function Core.sequenceGet.key ⟨[position, after], [item]⟩ [← placeOf level])
  | _ => reject place .sequence

/-- Whether an expression is made of static naturals: whether it is an index of an item and no
value. -/
def isStatic (scope : Scope) : Exp → Bool
  | .number _ _ => true
  | .use name [] none => (scope.find? name.key).isSome
  | .group _ inner => isStatic scope inner
  | .binary _ _ left right => isStatic scope left && isStatic scope right
  | _ => false

/-- A value that is true or false. -/
def isTruth (expression : Exp) (level : Nat) : Elab Unit := do
  if (← typeAt level) ≠ .bool then reject expression.position .truth

/-- The choice between two bodies, the one for false first. -/
def Site.choose (site : Site) (position : Position) (subject : Nat) (type : Ty) (no yes : Body) :
    Elab Nat := do
  site.make position (.branch type .boolean (← placeOf subject) [no, yes])

mutual

/-- **The value of an expression.** -/
def Site.value (site : Site) : Exp → Elab Nat
  | .number position value => site.compute position .nat (.natural (.literal value))
  | .truth position value => site.compute position .bool (.boolean value)
  | .string position bytes => site.compute position .bytes (.bytes ⟨bytes.toArray⟩)
  | .group _ inner => site.value inner
  | .use name statics none => do
    if !statics.isEmpty then reject name.position .value
    match (← get).scope.find? name.key with
    | some natural => site.compute name.position .nat (.natural natural.value)
    | none => site.named name
  | .use name statics (some arguments) =>
    site.apply name statics arguments (site.values arguments)
  | .tuple position parts => do site.tuple position (← site.values parts)
  | .list position items => do
    let levels ← site.values items
    let types ← typesAt levels
    let type := types.headD .bool
    match (items.zip types).find? (·.2 ≠ type) with
    | some (item, _) => reject item.position .alike
    | none =>
      site.compute position (.sequence (type.lift 2 0) (.literal items.length))
        (.sequence (← placesOf levels))
  | .part tuple place part => do site.part place (← site.value tuple) part
  | .item sequence place index => do
    match (← get).roundItem? sequence index with
    | some (name, binding) =>
      site.mayRead name.position binding
      return binding.level
    | none =>
      if !isStatic (← get).scope index then reject index.position .staticIndex
      site.item place (← site.value sequence) index
  | .negation position inner => site.inCode (.negation position inner) fun site => do
    let subject ← site.value inner
    isTruth inner subject
    site.choose position subject .bool (truth true) (truth false)
  | .binary operator place left right => do
    match operator with
    | .and | .or => site.inCode (.binary operator place left right) fun site => do
      let first ← site.value left
      isTruth left first
      let (type, second) ← arm (site.value right)
      if type ≠ .bool then reject right.position .truth
      let decided := same (← placeOf first)
      if operator = .and then site.choose place first .bool decided second
      else site.choose place first .bool second decided
    | .equal =>
      let first ← site.value left
      let second ← site.value right
      let type ← typeAt first
      if (← typeAt second) ≠ type then reject right.position .alike
      site.takes Core.dataEq.statics place type
      site.compute place .bool
        (.function Core.dataEq.key ⟨[], [type]⟩ [← placeOf first, ← placeOf second])
    | _ =>
      let first ← site.value left
      let second ← site.value right
      let types := (← typeAt first, ← typeAt second)
      match site.environment.meanings.find? fun meaning =>
        meaning.operator = operator && (meaning.left, meaning.right) = types with
      | some meaning =>
        let function := site.environment.vocabulary.functionInScope? meaning.function
        if function.any (·.statementOnly) then reject place .statementsAlone
        site.compute place meaning.result
          (.function meaning.function ⟨[], []⟩ [← placeOf first, ← placeOf second])
      | none => reject place .operator
  | .choose position condition yes no =>
    site.inCode (.choose position condition yes no) fun site => do
    let subject ← site.value condition
    isTruth condition subject
    let (type, first) ← arm (site.value yes)
    let (other, second) ← arm (site.value no)
    if other ≠ type then reject no.position .alike
    site.choose position subject type second first
  | .sequence position _ _ | .family position _ _ _ => reject position .value

/-- The values of expressions, in order. -/
def Site.values (site : Site) : List Exp → Elab (List Nat)
  | [] => return []
  | first :: rest => do return (← site.value first) :: (← site.values rest)

end

/-! ## Questions -/

/-- The operation that a name is of: one that a unit declares, or the query of a kind. -/
def Environment.operation (environment : Environment) (name : Name) :
    Except Refusal OperationDecl :=
  let declared := environment.vocabulary.operations.find? (·.key = .declared name.key)
  let query := (environment.vocabulary.kinds.find? (queryName ·.key = name.key)).map
    (·.operation .query)
  match declared, query with
  | some _, some _ => refuse name.position .twoOperations
  | some found, none | none, some found => .ok found
  | none, none => refuse name.position (.unknown .operation)

/-- The answer to a question. -/
def Site.ask (site : Site) (name : Name) (statics arguments : List Exp) : Elab Nat := do
  let found ← site.environment.operation name
  let given ← static (staticsOf site.environment · name.position found.statics.signature statics)
  let types ← typesOfUse name.position given found.parameters
  let reply ← typeOfUse name.position given found.reply
  counted name arguments types
  let levels ← site.values arguments
  matched arguments levels types
  site.make name.position (.op reply found.key given (← placesOf levels))

end

end Quod.Frontend
