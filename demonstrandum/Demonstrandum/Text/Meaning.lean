module

public import Quod.Datum.Check.Code
public import Quod.Datum.Unit
public import Quod.Frontend.Parse
public import Demonstrandum.Semantics.Spec.Eval

/-!
# What a text says

The definitions, the relations and the protocols of a text as functions, by recursion on its tree
and with one table of what each name stands for. A size is a natural, a type a ground type, and an
expression a process of a value with its type, whose operands are computed in order.

A definition gives a value of the type in its head. A relation is a truth value of a claim and a
witness, whose parts have the names of the ports of its protocol.

A protocol is said once for all who take part. What a statement says (`Act`) is what everyone knows
after it, the names with their types and with who holds each, what it puts on the wire, and what a
side does (`Side`). A side is some of the roles together, which run it, or the decision, which reads
what the roles that ran it said. Every message is said by the side that has its sender and heard by
the others, and each step of one role is taken by the side that has it. So the programs of a
protocol are one function at different sides (`Names.subject`).

`Says` compares the code of a text with it. The parser makes a tree of the characters, everything in
the text that has code has a line, and at every interpretation of the vocabulary, at all static
naturals and at all arguments the code in a line means what the text says. A test states it of each
text of the repository, and the kernel computes both sides. So it finds a mistake that the reader
makes between the tree of one of these texts and the code in a line, and one that projection makes
between a protocol and its programs.

For this the meaning is said apart from the reader. This module imports the parser
(`Quod.Frontend.Parse`), the records of units, which say the operators (`Quod.Datum.Unit`), the
check of code (`Quod.Datum.Check.Code`), which a line asks of its code, and the meaning of code
(`Semantics.Spec`), from which it has what a function of a unit gives, what an operation is and what
the rounds of a loop are. It imports nothing of what the reader does with the tree and nothing of a
description, and `scripts/check_layers.py` refuses both.

What is not compared here: how the characters become a tree; which ports of a tree are those of the
results of a protocol, for which the reader and this module call one function (`Results.ports`), so
that a mistake there is on both sides; the vocabulary, which is the one that the reader gives, with
the kinds of oracle message that the text declares; and a scheme. A text that the reader refuses may
have a meaning. An operator is found by the types of its operands as types of values, and the reader
finds it by the types as they are written: in an accepted text an operator has one function on one
type of values.
-/

namespace Demonstrandum.Text

open Quod.Datum Quod.Frontend

@[expose] public section

variable {vocabulary : Vocabulary}

/-! ## What names stand for -/

/-- The values that names stand for. -/
abbrev Values (I : Interpretation vocabulary) := List (Key × Val I.carrier)

/-- The roles that hold a value, and none where everyone does. -/
abbrev Holders := Option (List Key)

/-- What everyone knows of a value that has a name. -/
structure Known where
  type : GroundTy
  holders : Holders := none

/-- What an expression says. -/
structure Said (I : Interpretation vocabulary) where
  /-- The type of its value, which everyone knows. -/
  type : GroundTy
  /-- Its value, as one who holds the values of its names computes it. -/
  value : Values I → Process I (Val I.carrier)

/-- A definition or a relation of a text, or a program of a protocol, at static naturals. -/
structure Defined (I : Interpretation vocabulary) where
  /-- The types of the parameters. -/
  parameters : List GroundTy
  /-- The type of what it gives. -/
  result : GroundTy
  /-- What it gives at arguments. -/
  gives : List (Val I.carrier) → Process I (Val I.carrier)

/-- Who does what the statements of a text say: some roles of a protocol together, while it runs,
or the decision, which comes afterwards and reads what was said in public. A definition is computed
with no role. -/
structure Side where
  runs : Key → Bool := fun _ => false
  /-- The address of the player of a role, which a private message alone reads. -/
  address : Key → Option Nat := fun _ => none
  decides : Bool := false

/-- What a side has: the values that it holds, and the wire. That is what was said in public, each
message an entry, and for the decision what is still to be read. -/
structure State (I : Interpretation vocabulary) where
  values : Values I
  wire : List (Val I.carrier) := []

/-- What statements say. -/
structure Act (I : Interpretation vocabulary) where
  /-- What everyone knows of the names after them. -/
  known : List (Key × Known)
  /-- The types of the entries that they put on the wire. -/
  wire : List GroundTy := []
  /-- What each side does. -/
  run : Side → State I → Process I (State I)

/-- A protocol of a text at static naturals. -/
structure Played (I : Interpretation vocabulary) where
  naturals : List (Key × Nat)
  roles : List Key
  /-- The roles of the public verifier. -/
  verifiers : List Key
  ports : List (Key × Known)
  results : List (Key × Known)
  /-- The types of the entries of its wire. -/
  wire : List GroundTy
  /-- What each side does, from the values of the ports that it holds to those of the results. -/
  run : Side → State I → Process I (State I)

/-- What the names of a text stand for, and its operators. -/
structure Names (I : Interpretation vocabulary) where
  /-- The operators that the units in use give, each with a function that it stands for. -/
  operators : List (Operator × Key)
  types : List (Key × (List Nat → Option GroundTy)) := []
  definitions : List (Key × (List Nat → Option (Defined I))) := []
  /-- Each protocol with the number of its static naturals. -/
  protocols : List (Key × Nat × (List Nat → Option (Played I))) := []
  naturals : List (Key × Nat) := []
  known : List (Key × Known) := []
  /-- The roles of the protocol, in the body of one. -/
  roles : List Key := []

variable {I : Interpretation vocabulary}

/-- What is there, or a fault. -/
def there {α : Type} (found : Option α) : Process I α := orEnd (inScope found)

/-- The names where static naturals stand for these sizes, one for each. -/
def Names.at (names : Names I) (naturals : List Name) (sizes : List Nat) : Option (Names I) :=
  if naturals.length = sizes.length then
    some { names with naturals := (naturals.map (·.key)).zip sizes }
  else none

/-! ## Sizes and types -/

/-- **The natural that a size is.** -/
def Names.size (names : Names I) : Exp → Option Nat
  | .number _ value => some value
  | .use name [] none => names.naturals.lookup name.key
  | .group _ inner => names.size inner
  | .binary operator _ left right => do
    let left ← names.size left
    let right ← names.size right
    match operator with
    | .plus => some (left + right)
    | .minus => some (left - right)
    | .times => some (left * right)
    | .power => some (left ^ right)
    | _ => none
  | _ => none

/-- The type that a name is at sizes: one of the language, one that the text names, or one of a
unit. -/
def Names.named (names : Names I) (name : Key) (sizes : List Exp) : Option GroundTy :=
  if name = key% "bool" then some .bool
  else if name = key% "nat" then some .nat
  else if name = key% "bytes" then some .bytes
  else if name = key% "index" then return .bounded (← names.size (← sizes.head?))
  else match names.types.lookup name with
    | some type => do type (← sizes.mapM names.size)
    | none => some (.primitive name)

mutual

/-- **The type that an expression is.** In a list of types an item without one counts as the empty
tuple. -/
def Names.type : Names I → Exp → Option GroundTy
  | names, .group _ inner => names.type inner
  | names, .tuple _ parts => return .tuple (← names.typesOf 0 parts)
  | names, .sequence _ item length => do
    let item ← names.type item
    return .sequence (← names.size length) fun _ => item
  | names, .family _ item index length => do
    return .sequence (← names.size length) fun place =>
      (Names.type { names with naturals := (index.key, place.val) :: names.naturals } item).getD
        (.tuple [])
  | names, .use name [.use kind statics none] none =>
    if name.key = key% "Oracle" then do
      let declared ← vocabulary.kind? kind.key
      return .handle kind.key (← (statics.take declared.statics.naturals).mapM names.size)
        (← names.typesOf declared.statics.naturals statics)
    else names.named name.key [.use kind statics none]
  | names, .use name statics none => names.named name.key statics
  | _, _ => none

/-- The types that expressions are, after the first `skip` of them. -/
def Names.typesOf : Names I → (skip : Nat) → List Exp → Option (List GroundTy)
  | _, _, [] => some []
  | names, skip + 1, _ :: rest => names.typesOf skip rest
  | names, 0, first :: rest => return (← names.type first) :: (← names.typesOf 0 rest)

end

/-- Static arguments: `naturals` sizes, and then types. -/
def Names.statics (names : Names I) (naturals : Nat) (statics : List Exp) :
    Option (List Nat × List GroundTy) :=
  return (← (statics.take naturals).mapM names.size, ← names.typesOf naturals statics)

/-! ## Expressions -/

/-- The parts of a tuple. -/
def parts : Val I.carrier → Option (List (Val I.carrier))
  | .tuple parts => some parts
  | _ => none

/-- An item of a sequence. -/
def item (place : Nat) (whole : Val I.carrier) : Option (Val I.carrier) := do
  (← itemsAt [whole] place).head?

/-- Whether a value is true. -/
def isTrue : Val I.carrier → Option Bool
  | .bool value => some value
  | _ => none

/-- A function of the units or of the language at static arguments: the type of what it gives, and
what it gives at values. -/
def function (name : Key) (sizes : List Nat) (types : List GroundTy) :
    Option (GroundTy × (List (Val I.carrier) → Process I (Val I.carrier))) := do
  let statics := Statics.ofTypes sizes types
  return (statics.ground (← vocabulary.functionInScope? name).result,
    fun arguments => orEnd (I.apply name statics arguments))

/-- Whether a function of the units is one on two values of these types. -/
def isOn (vocabulary : Vocabulary) (left right : GroundTy) (function : Key) : Bool :=
  match vocabulary.function? function with
  | some declaration => declaration.statics = ⟨0, []⟩ &&
      declaration.parameters.map (·.eval [] [] []) = [left, right]
  | none => false

/-- What an operator is on values of these types: whether two values are the same data, or the
function that the record of a unit gives to the operator there. -/
def Names.operator (names : Names I) (operator : Operator) (left right : GroundTy) :
    Option (GroundTy × (List (Val I.carrier) → Process I (Val I.carrier))) :=
  if operator = .equal then function Core.dataEq.key [] [left]
  else do
    let given ← names.operators.find? fun given =>
      given.1 = operator && isOn vocabulary left right given.2
    function given.2 [] []

/-- What a name is at static arguments: a definition of the text, or a function of the units. -/
def Names.applied (names : Names I) (name : Key) (statics : List Exp) :
    Option (GroundTy × (List (Val I.carrier) → Process I (Val I.carrier))) :=
  match names.definitions.lookup name with
  | some definition => do
    let defined ← definition (← statics.mapM names.size)
    return (defined.result, defined.gives)
  | none => do
    let declaration ← vocabulary.functionInScope? name
    let (sizes, types) ← names.statics declaration.statics.naturals statics
    function name sizes types

mutual

/-- **What an expression says.** Operands are computed in order, and `and`, `or` and `if` compute
what decides and nothing else. -/
def Names.value (names : Names I) : Exp → Option (Said I)
  | .number _ value => some ⟨.nat, fun _ => return .nat value⟩
  | .truth _ value => some ⟨.bool, fun _ => return .bool value⟩
  | .string _ bytes => some ⟨.bytes, fun _ => return .bytes ⟨bytes.toArray⟩⟩
  | .group _ inner => names.value inner
  | .use name [] none =>
    match names.naturals.lookup name.key with
    | some value => some ⟨.nat, fun _ => return .nat value⟩
    | none => do
      let known ← names.known.lookup name.key
      return ⟨known.type, fun values => there (values.lookup name.key)⟩
  | .use name statics (some arguments) => do
    let (type, gives) ← names.applied name.key statics
    let arguments ← names.valuesOf arguments
    return ⟨type, fun values => do gives (← arguments.mapM (·.value values))⟩
  | .tuple _ parts => do
    let parts ← names.valuesOf parts
    return ⟨.tuple (parts.map (·.type)), fun values =>
      return .tuple (← parts.mapM (·.value values))⟩
  | .list _ items => do
    let items ← names.valuesOf items
    let first ← items.head?
    return ⟨.sequence items.length fun _ => first.type, fun values =>
      return .sequence (← items.mapM (·.value values)).toArray⟩
  | .part whole _ place => do
    let whole ← names.value whole
    let .tuple types := whole.type | none
    return ⟨← types[place]?, fun values => do
      there ((← there (Text.parts (← whole.value values)))[place]?)⟩
  | .item whole _ place => do
    let whole ← names.value whole
    let place ← names.size place
    let .sequence length type := whole.type | none
    if below : place < length then
      return ⟨type ⟨place, below⟩, fun values => do there (item place (← whole.value values))⟩
    else none
  | .negation _ inner => do
    let inner ← names.value inner
    return ⟨.bool, fun values => return .bool !(← there (isTrue (← inner.value values)))⟩
  | .binary .and _ left right => do
    let left ← names.value left
    let right ← names.value right
    return ⟨.bool, fun values => do
      if ← there (isTrue (← left.value values)) then right.value values else return .bool false⟩
  | .binary .or _ left right => do
    let left ← names.value left
    let right ← names.value right
    return ⟨.bool, fun values => do
      if ← there (isTrue (← left.value values)) then return .bool true else right.value values⟩
  | .binary operator _ left right => do
    let left ← names.value left
    let right ← names.value right
    let (type, gives) ← names.operator operator left.type right.type
    return ⟨type, fun values => do gives [← left.value values, ← right.value values]⟩
  | .choose _ condition yes no => do
    let condition ← names.value condition
    let yes ← names.value yes
    let no ← names.value no
    return ⟨yes.type, fun values => do
      if ← there (isTrue (← condition.value values)) then yes.value values else no.value values⟩
  | _ => none

/-- What expressions say, in order. -/
def Names.valuesOf (names : Names I) : List Exp → Option (List (Said I))
  | [] => some []
  | first :: rest => return (← names.value first) :: (← names.valuesOf rest)

end

/-! ## Steps -/

/-- What the names of a pattern stand for, of a whole that may have parts. -/
def bindings {α : Type} (whole : α) (parts : Option (List α)) : Pattern → Option (List (Key × α))
  | .whole name => some [(name.key, whole)]
  | .parts _ names => do
    return (names.zip (← parts)).filterMap fun (part, value) =>
      match part with
      | .named name => some (name.key, value)
      | .dropped _ => none

/-- What everyone knows of the names of a pattern, for a value of this type. -/
def knownOf (pattern : Pattern) (type : GroundTy) (holders : Holders) :
    Option (List (Key × Known)) := do
  let types ← bindings type (match type with | .tuple types => some types | _ => none) pattern
  return types.map fun (name, type) => (name, ⟨type, holders⟩)

/-- The values of names, and by the names of a pattern this one. -/
def holding (values : Values I) (pattern : Pattern) (value : Val I.carrier) :
    Process I (Values I) :=
  return values ++ (← there (bindings value (parts value) pattern))

/-- Names, some of which stand for something new. -/
def setting {α : Type} (new names : List (Key × α)) : List (Key × α) :=
  names.map fun (name, old) => (name, (new.lookup name).getD old)

/-- The answer to an operation at static arguments and values. -/
def performed (key : OperationKey) (sizes : List Nat) (types : List GroundTy)
    (arguments : List (Val I.carrier)) : Process I (Val I.carrier) := do
  let operation ← orEnd (Operation.ofValues I key sizes types arguments)
  return encode I.carrier _ (← perform operation)

/-- Whether a side holds what these roles hold. -/
def Side.holds (side : Side) (holders : Holders) : Bool :=
  holders.all (·.any side.runs)

/-- The value of each of these expressions that a side computes, by the name of its place. -/
def Side.fill (side : Side) (values : Values I) (places : List ((Key × Known) × Said I)) :
    Process I (Values I) :=
  places.filterMapM fun ((name, known), said) => do
    if side.holds known.holders then return some (name, ← said.value values) else return none

/-- **One role computes, or everyone**: who does holds the value by the names of a pattern. -/
def Names.own (names : Names I) (holders : Holders) (pattern : Pattern) (said : Said I) :
    Option (Act I) := do
  return {
    known := names.known ++ (← knownOf pattern said.type holders)
    run := fun side state => do
      if side.holds holders then
        return { state with values := ← holding state.values pattern (← said.value state.values) }
      else return state }

/-- **An entry of the wire**, which a side that runs makes and the decision reads. `within` gives
the entry and the values after it. It is given the entry that is read, and the empty tuple where
none is. -/
def State.entry (state : State I) (side : Side)
    (within : Val I.carrier → Process I (Val I.carrier × Values I)) : Process I (State I) :=
  if side.decides then
    match state.wire with
    | entry :: wire => return ⟨(← within entry).2, wire⟩
    | [] => exit .fault
  else do
    let (entry, values) ← within (.tuple [])
    return ⟨values, state.wire ++ [entry]⟩

/-- **A value that comes on the wire**, and that everyone holds: a side that runs has it by `live`,
and the decision reads it. -/
def Names.heard (names : Names I) (pattern : Pattern) (type : GroundTy)
    (live : Side → Values I → Process I (Val I.carrier)) : Option (Act I) := do
  return {
    known := names.known ++ (← knownOf pattern type none)
    wire := [type]
    run := fun side state => state.entry side fun entry => do
      let value ← if side.decides then pure entry else live side state.values
      return (value, ← holding state.values pattern value) }

/-- **A check**, which the decision alone makes. It rejects where the value is not true. -/
def Names.checked (names : Names I) (asked : Values I → Process I (Process I (Val I.carrier))) :
    Act I where
  known := names.known
  run side state := do
    let value ← asked state.values
    if side.decides then
      if ← there (isTrue (← value)) then return state else exit .reject
    else return state

/-- What a check asks of a value. Where it applies a definition everyone computes the arguments, and
the decision the rest. -/
def Names.asked (names : Names I) : Exp → Option (Values I → Process I (Process I (Val I.carrier)))
  | .group _ inner => names.asked inner
  | .use name statics (some arguments) => do
    if (names.definitions.lookup name.key).isSome then
      let (_, gives) ← names.applied name.key statics
      let arguments ← names.valuesOf arguments
      return fun values => return gives (← arguments.mapM (·.value values))
    else
      let said ← names.value (.use name statics (some arguments))
      return fun values => return said.value values
  | value => do
    let said ← names.value value
    return fun values => return said.value values

/-- Who computes, or holds: the roles of a mark, and where there is none those of the block. -/
def holders (block : Holders) : Option Roles → Holders
  | none => block
  | some (.one role) => some [role.key]
  | some _ => none

/-- The role that a message is from, where the text does not say it: the one that holds all that the
value reads. So the names that it holds say what the value is. -/
def Names.sender (names : Names I) (value : Exp) : Option Key :=
  names.roles.find? fun role =>
    let known := names.known.filter fun (_, known) => known.holders.all (·.contains role)
    (Names.value { names with known } value).isSome

/-- The operation that a name is of: one that a unit declares, or the query of a kind, whose name is
that of the kind and `::query`. In the key of a path a dot stands in the place of `::`. -/
def operationOf (vocabulary : Vocabulary) (name : Key) : Option OperationDecl :=
  vocabulary.operations.find? (·.key = .declared name) <|>
    (vocabulary.kinds.find? (·.key.counted key% "query" = name)).map (·.operation .query)

mutual

/-- The names that a statement updates. -/
def updated : Stmt → List Key
  | .update name _ => [name.key]
  | .block _ body | .loop _ _ _ _ _ body => updatedAll body
  | _ => []

/-- The names that statements update. -/
def updatedAll : List Stmt → List Key
  | [] => []
  | first :: rest => updated first ++ updatedAll rest

end

/-- What is known in a round of a loop. The index stands for the number of the round, and a name
whose type the loop writes has that type there. -/
def Names.round (names : Names I) (index : Name) (carried : List Typed) (round : Nat) :
    Option (Names I) := do
  let names := { names with naturals := (index.key, round) :: names.naturals }
  let types ← carried.mapM fun typed => return (typed.name.key, ← names.type typed.type)
  return { names with known := names.known.map fun (name, known) =>
    (name, { known with type := (types.lookup name).getD known.type }) }

/-- What is to be read in a round of a loop, whose rounds are one entry of the wire. -/
def Side.inRound (side : Side) (entry : Val I.carrier) (round : Nat) :
    Option (List (Val I.carrier)) :=
  if side.decides then do parts (← item round entry) else some []

/-! ## Statements -/

mutual

/-- **What a statement says**, in the block of a role or outside of every block. -/
def Names.act (names : Names I) (block : Holders) : Stmt → Option (Act I)
  | .bind _ _ pattern held value => do
    names.own (holders block held) pattern (← names.value value)
  | .sample name held type => do
    let type ← names.type type
    names.own (holders block held) (.whole name)
      ⟨type, fun _ => performed Core.sample.key [] [type] []⟩
  | .ask pattern held operation statics arguments => do
    let declaration ← operationOf vocabulary operation.key
    let (sizes, types) ← names.statics declaration.statics.naturals statics
    let arguments ← names.valuesOf arguments
    names.own (holders block held) pattern
      ⟨(Statics.ofTypes sizes types).ground declaration.reply, fun values => do
        performed declaration.key sizes types (← arguments.mapM (·.value values))⟩
  | .update name value => do
    let said ← names.value value
    let known ← names.known.lookup name.key
    return {
      known := setting [(name.key, { known with type := said.type })] names.known
      run := fun side state => do
        if side.holds block then
          let value ← said.value state.values
          return { state with values := setting [(name.key, value)] state.values }
        else return state }
  | .send pattern value sender privately receivers oracle => do
    let sender ← sender.map (·.key) <|> names.sender value
    let said ← names.value value
    match privately, receivers, oracle with
    | false, _, none =>
      names.heard pattern said.type fun side values => do
        if side.runs sender then
          let value ← said.value values
          let _ ← performed Core.send.key [] [said.type] [value]
          return value
        else performed Core.receive.key [] [said.type] []
    | false, _, some (.use kind statics none) => do
      let declared ← vocabulary.kind? kind.key
      let (sizes, types) ← names.statics declared.statics.naturals statics
      names.heard pattern (.handle kind.key sizes types) fun side values => do
        if side.runs sender then
          performed (.ofKind kind.key .send) sizes types [← said.value values]
        else performed (.ofKind kind.key .receive) sizes types []
    | true, .one receiver, none => do
      return {
        known := names.known ++ (← knownOf pattern said.type (some [sender, receiver.key]))
        run := fun side state => do
          let channel := do return [← side.address sender, ← side.address receiver.key]
          if side.runs sender then
            let value ← said.value state.values
            if !side.runs receiver.key then
              let _ ← performed Core.sendTo.key (← there channel) [said.type] [value]
            return { state with values := ← holding state.values pattern value }
          else if side.runs receiver.key then
            let value ← performed Core.receiveFrom.key (← there channel) [said.type] []
            return { state with values := ← holding state.values pattern value }
          else return state }
    | _, _, _ => none
  | .draw pattern type sender _ => do
    let type ← names.type type
    names.heard pattern type fun side _ =>
      performed (if side.runs sender.key then Core.coin.key else Core.getCoin.key) [] [type] []
  | .call _ pattern protocol statics arguments players => do
    let called ← (← names.protocols.lookup protocol.key).2 (← statics.mapM names.size)
    let arguments ← names.valuesOf arguments
    let player (role : Key) := ((players.find? (·.1.key = role)).map (·.2.key)).getD role
    let results ← match pattern with
      | none => some []
      | some pattern => do bindings (← called.results.head?) (some called.results) pattern
    return {
      known := names.known ++ results.map fun (name, _, known) =>
        (name, { known with holders := known.holders.map (·.map player) })
      wire := [.tuple called.wire]
      run := fun side state => state.entry side fun entry => do
        let inside := { side with runs := side.runs ∘ player, address := side.address ∘ player }
        let given ← inside.fill state.values (called.ports.zip arguments)
        let after ← called.run inside ⟨given, ← there (parts entry)⟩
        return (.tuple after.wire, state.values ++ results.filterMap fun (name, result, _) =>
          (after.values.lookup result).map (name, ·)) }
  | .guard _ _ value => return names.checked (← names.asked value)
  | .check _ _ body => do
    let verdict ← names.suite body
    return names.checked fun values => return verdict values
  | .block role body => names.actAll (some [role.key]) body
  | .loop _ index bound carried collected body => do
    let count ← names.size bound
    let inside (round : Nat) : Option (Act I) := do
      (← names.round index carried round).actAll block body
    let typeAt (name : Name) (round : Fin count) : GroundTy :=
      (((inside round).bind (·.known.lookup name.key)).map (·.type)).getD (.tuple [])
    return {
      known := (← names.round index carried count).known ++ collected.map fun (target, source) =>
        (target.key, { type := .sequence count (typeAt source) })
      wire := [.sequence count fun round => .tuple (((inside round).map (·.wire)).getD [])]
      run := fun side state => state.entry side fun entry => do
        let moving := state.values.filter fun (name, _) => (updatedAll body).contains name
        let (last, items) ← rounds count (ι := fun _ => Val I.carrier × Values I)
          (fun round now => do
            let act ← there (inside round.val)
            let after ← act.run side
              ⟨setting now state.values, ← there (side.inRound entry round.val)⟩
            return (setting after.values moving, .tuple after.wire,
              ← there (collected.mapM fun (target, source) =>
                return (target.key, ← after.values.lookup source.key))))
          moving
        return (.sequence (.ofFn fun round => (items round).1),
          setting last state.values ++ collected.map fun (target, _) => (target.key,
            .sequence (.ofFn fun round => ((items round).2.lookup target.key).getD (.tuple [])))) }
  | .result .. => none

/-- What statements say, in order. -/
def Names.actAll (names : Names I) (block : Holders) : List Stmt → Option (Act I)
  | [] => some { known := names.known, run := fun _ state => return state }
  | first :: rest => do
    let first ← names.act block first
    let rest ← Names.actAll { names with known := first.known } block rest
    return {
      known := rest.known
      wire := first.wire ++ rest.wire
      run := fun side state => do rest.run side (← first.run side state) }

/-- What a suite gives, from the values of the names before it: the value of its `return`, which
stands last. -/
def Names.suite (names : Names I) : List Stmt → Option (Values I → Process I (Val I.carrier))
  | [.result _ value] => do return (← names.value value).value
  | first :: rest => do
    let first ← names.act none first
    let rest ← Names.suite { names with known := first.known } rest
    return fun values => do rest (← first.run {} { values }).values
  | [] => none

end

/-! ## Declarations -/

/-- What a body gives, from the values of the names before it. A definition whose body is elsewhere
(`= given`) says nothing here. -/
def Names.body (names : Names I) : Code → Option (Values I → Process I (Val I.carrier))
  | .line value => do return (← names.value value).value
  | .suite body => names.suite body
  | .given => none

/-- **What a definition says** at static naturals, where the names stand for what is declared before
it. -/
def Names.definition (names : Names I) (item : DefItem) (sizes : List Nat) :
    Option (Defined I) := do
  let names ← names.at item.naturals sizes
  let parameters ← item.parameters.mapM (names.type ·.type)
  let keys := item.parameters.map (·.name.key)
  let body ← Names.body { names with known := keys.zip (parameters.map ({ type := · })) } item.code
  return ⟨parameters, ← names.type item.result, fun arguments => body (keys.zip arguments)⟩

/-- A port or a result in the head of a protocol. -/
def Names.port (names : Names I) (port : Port) : Option (Key × Known) := do
  return (port.name.key, ⟨← names.type port.type, holders none port.held⟩)

/-- **What a protocol says** at static naturals, where the names stand for what is declared before
it. -/
def Names.protocol (names : Names I) (item : ProtocolItem) (sizes : List Nat) :
    Option (Played I) := do
  let names ← names.at item.naturals sizes
  let ports ← item.ports.mapM names.port
  let results ← item.results.ports.mapM names.port
  let (body, returned) : List Stmt × List Exp := match item.body.getLast?, results with
    | some (.result _ value), [_] => (item.body.dropLast, [value])
    | some (.result _ (.tuple _ values)), _ => (item.body.dropLast, values)
    | _, _ => (item.body, [])
  let act ← Names.actAll
    { names with known := ports, roles := item.roles.map (·.name.key) } none body
  let returned ← Names.valuesOf { names with known := act.known } returned
  return {
    naturals := names.naturals
    roles := item.roles.map (·.name.key)
    verifiers := (item.roles.filter (·.isPublic)).map (·.name.key)
    ports, results
    wire := act.wire
    run := fun side state => do
      let after ← act.run side state
      return { after with values := ← side.fill after.values (results.zip returned) } }

/-- One of several: the one where there is one, and otherwise the tuple of them. -/
def together {α : Type} (tuple : List α → α) : List α → α
  | [one] => one
  | several => tuple several

/-- The type of the one value that places have together. -/
def typeOf (places : List (Key × Known)) : GroundTy :=
  together .tuple (places.map (·.2.type))

/-- The values of places, from the one that they have together. -/
def apart : List (Key × Known) → Val I.carrier → Option (Values I)
  | [(name, _)], whole => some [(name, whole)]
  | places, whole => return (places.map (·.1)).zip (← parts whole)

/-- **What a relation says** at the static naturals of its protocol, where the names stand for what
is declared before it. It is of the claim, which everyone is given, and of the witness, which one
role alone is given. -/
def Names.relation (names : Names I) (item : RelationItem) (sizes : List Nat) :
    Option (Defined I) := do
  let played ← (← names.protocols.lookup item.protocol.key).2 sizes
  let (claim, witness) := played.ports.partition (·.2.holders.isNone)
  let body ← Names.body { names with naturals := played.naturals, known := played.ports } item.code
  return ⟨[typeOf claim, typeOf witness], .bool, fun
    | [ofClaim, ofWitness] => do
      body ((← there (apart claim ofClaim)) ++ (← there (apart witness ofWitness)))
    | _ => exit .fault⟩

/-- The names after a declaration. -/
def Names.declare (names : Names I) : Item → Names I
  | .type item => { names with types :=
      (item.name.key, fun sizes => do (← names.at item.naturals sizes).type item.type) ::
        names.types }
  | .definition item =>
    { names with definitions := (item.name.key, names.definition item) :: names.definitions }
  | .relation item =>
    { names with definitions := (item.name.key, names.relation item) :: names.definitions }
  | .protocol item =>
    { names with protocols :=
        (item.name.key, item.naturals.length, names.protocol item) :: names.protocols }
  | .scheme _ => names

/-- The operator that a unit writes with a sign. -/
def sign : UnitOperator → Operator
  | .plus => .plus
  | .minus => .minus
  | .times => .times
  | .power => .power

/-- The operators that a line with `use` gives: those of the record of the unit. -/
def operatorsOf (records : List UnitRecord) (use : UseItem) : List (Operator × Key) :=
  match UnitRecord.find? records ⟨use.name.key, use.version⟩ with
  | some record => record.operators.map fun (operator, function) => (sign operator, function)
  | none => []

/-- **What the names of a text stand for** after its declarations, where these are the records of
units. -/
def Names.ofFile (records : List UnitRecord) (file : File) : Names I :=
  file.items.foldl Names.declare { operators := file.uses.flatMap (operatorsOf records) }

/-! ## The programs of a protocol -/

/-- What a text gives code to. -/
inductive Subject where
  /-- A definition or a relation. -/
  | definition (name : Key)
  /-- What some roles of a protocol do together, from the claim and what each of them starts with.
  It gives what was said, the results that everyone holds, and those of each of them. -/
  | live (protocol : Key) (group : List Key)
  /-- What the public verifiers of a protocol hear and draw, from the claim. It gives what was
  said. -/
  | heard (protocol : Key)
  /-- The decision of a protocol, from the claim and what was said. It gives the results that
  everyone holds. -/
  | decision (protocol : Key)
  deriving DecidableEq

/-- The type of what one holder has of these places. -/
def heldType (places : List (Key × Known)) (holder : Holders) : GroundTy :=
  typeOf (places.filter (·.2.holders = holder))

/-- **What a side of a protocol does**, from one value for each of these holders to what was said
and one value for each of them. -/
def Played.between (played : Played I) (parties : List Holders) (side : Side)
    (arguments wire : List (Val I.carrier)) :
    Process I (List (Val I.carrier) × List (Val I.carrier)) := do
  let values ← there ((parties.zip arguments).mapM fun (party, value) =>
    apart (played.ports.filter (·.2.holders = party)) value)
  let after ← played.run side ⟨values.flatten, wire⟩
  return (after.wire, parties.map fun party => together .tuple
    ((played.results.filter (·.2.holders = party)).filterMap (after.values.lookup ·.1)))

/-- **What a text says of a subject**, at the naturals of its code. These are the static naturals,
and for roles that run then an address for each role of the protocol. -/
def Names.subject (names : Names I) (subject : Subject) (naturals : List Nat) :
    Option (Defined I) :=
  match subject with
  | .definition name => do (← names.definitions.lookup name) naturals
  | .live protocol group => do
    let (count, played) ← names.protocols.lookup protocol
    let played ← played (naturals.take count)
    let addresses := naturals.drop count
    let own : List Holders := (played.roles.filter group.contains).map fun role => some [role]
    let side : Side :=
      { runs := group.contains, address := ((played.roles.zip addresses).lookup ·) }
    if addresses.length = played.roles.length then
      return {
        parameters := (none :: own).map (heldType played.ports)
        result := .tuple [.tuple played.wire, heldType played.results none,
          .tuple (own.map (heldType played.results))]
        gives := fun arguments => do
          let (wire, output :: results) ← played.between (none :: own) side arguments []
            | exit .fault
          return .tuple [.tuple wire, output, .tuple results] }
    else none
  | .heard protocol => do
    let played ← (← names.protocols.lookup protocol).2 naturals
    let side : Side :=
      { runs := played.verifiers.contains, address := (played.roles.zipIdx.lookup ·) }
    return {
      parameters := [heldType played.ports none]
      result := .tuple played.wire
      gives := fun arguments => do
        return .tuple (← played.between [none] side arguments []).1 }
  | .decision protocol => do
    let played ← (← names.protocols.lookup protocol).2 naturals
    return {
      parameters := [heldType played.ports none, .tuple played.wire]
      result := heldType played.results none
      gives := fun
        | [claim, .tuple wire] => do
          there (← played.between [none] { decides := true } [claim] wire).2.head?
        | _ => exit .fault }

/-! ## Code beside a text -/

/-- The code of a subject, which the reader or projection may have none of. -/
structure Line where
  subject : Subject
  code : Option Resolved

/-- The types of the parameters of code at naturals. -/
abbrev parametersAt (code : Resolved) (naturals : List Nat) : List GroundTy :=
  code.signature.parameters.map (·.eval naturals [] [])

/-- **The code in a line means what the text says** of its subject. The code passes its check in the
vocabulary. At all naturals that its signature can take the text gives the parameters and the result
the types of the signature, and at all arguments of these types the two ask the same questions in
the same order, and at the same answers they give the same value or end alike.

Code that passes its check ends with no fault at such arguments (`Demonstrandum.meaning_safe`), and
so what the text says ends with none either: no line holds because both sides fail. The types are
those of the text, so whether there are arguments at all is a matter of the text alone. There are
none where a parameter has a type with no value, as `index<0>`, and `Says.withoutArguments` finds
the lines that have none at one number. -/
def Names.Says (names : Names I) (line : Line) : Prop :=
  ∃ code, line.code = some code ∧ code.checked vocabulary = true ∧
    ∀ naturals, naturals.length = code.signature.naturals →
      ∃ said, names.subject line.subject naturals = some said ∧
        said.parameters = parametersAt code naturals ∧
        said.result = code.signature.result.eval naturals [] [] ∧
        ∀ arguments : ElAll I.carrier (parametersAt code naturals),
          said.gives (encodeAll I.carrier _ arguments) =
            meaning I code naturals (encodeAll I.carrier _ arguments)

/-- What a text gives code to, where one of each list has a line: each definition with a body in the
text, each relation, and of each protocol the programs that a goal can name. These are what the
roles beside the public verifiers do together, what all roles do together, which is how a setup is
run, the decision, and what the public verifiers hear. Verifiers that do more than hear have no code
of the last, and then it is what they do. -/
def subjects (file : File) : List (List Subject) :=
  file.items.flatMap fun
    | .definition { code := .given, .. } => []
    | .definition item => [[.definition item.name.key]]
    | .relation item => [[.definition item.name.key]]
    | .protocol { name, roles, .. } =>
      let (verifiers, others) := roles.partition (·.isPublic)
      let live (group : List RoleItem) := Subject.live name.key (group.map (·.name.key))
      [[live others], [live roles], [.decision name.key], [.heard name.key, live verifiers]]
    | _ => []

/-- **The code of a text means what the text says.** The parser makes a tree of these characters.
Everything that the text gives code to has a line (`subjects`). And at every interpretation of the
vocabulary the code in each line means what the text says (`Names.Says`), where an operator stands
for the function that these records of units give it.

An interpretation says what the values of each primitive type are, one at least, how they are bytes
and which of the types are counted, and it gives each function of the units one on such values. This
one gives a value at all arguments, unless the declaration is guarded or the type that the function
has there is one without a value (`GroundTy.hasValue`). Nothing else is assumed of what an
interpretation gives, and no law of a unit. What it asks of the vocabulary follows from the check of
the vocabulary. That the vocabulary passes the check is part of the statement, so there is an
interpretation.

It does not say that the reader accepts the text. The reader alone judges whether an expression has
the type that its place asks for. And some of what stands in a text is not compared: the words `pub`
and `mut`, what a definition lists after `asks`, to whom a message or a coin goes that everyone
hears, and the role of a check, which is the decision's. It holds of no text in which something with
a line uses a definition whose body is elsewhere, since the text does not say what that one
gives. -/
def Says (vocabulary : Vocabulary) (records : List UnitRecord) (characters : List Nat)
    (lines : List Line) : Prop :=
  ∃ file, parse characters = .ok file ∧
    (∀ each ∈ subjects file, ∃ line ∈ lines, line.subject ∈ each) ∧
    vocabulary.check = .ok () ∧ ∀ I : Interpretation vocabulary, ∀ line ∈ lines,
      (Names.ofFile (I := I) records file).Says line

/-- What those lines of such a theorem are of that have no arguments where each of their naturals is
this number. A parameter has a type with no value there, and so nothing is said of what the code
gives. Where the list is empty at one number, a line can have no arguments at another. -/
def Says.withoutArguments {records : List UnitRecord} {characters : List Nat} {lines : List Line}
    (_ : Says vocabulary records characters lines) (number : Nat) : List Subject :=
  (lines.filter fun line => !line.code.any fun code =>
    GroundTy.hasValueAll (parametersAt code (.replicate code.signature.naturals number))).map
      (·.subject)

end

end Demonstrandum.Text
