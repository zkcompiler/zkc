module

public import Quod.Datum.Check.Code
public import Quod.Datum.Unit
public import Quod.Frontend.Parse
public import Demonstrandum.Semantics.Spec.Eval

/-!
# What a text says

The definitions and the relations of a text as functions, by recursion on its tree and with one
table of what each name stands for. A size is a natural, a type a ground type, and an expression a
process of a value with its type, whose operands are computed in order. A definition gives a value
of the type in its head. A relation is a truth value of a claim and a witness, whose parts have the
names of the ports of its protocol.

`Says` compares the code of a text with it. The parser makes a tree of the characters, each
definition and each relation with a body in the text has a line with its code, and at every
interpretation of the vocabulary the code in each line means what the text says. A test states it of
each text of the repository, and the kernel computes both sides. So it finds a mistake that the
reader makes between the tree of one of these texts and the code in a line.

For this the meaning is said apart from the reader. This module imports the parser
(`Quod.Frontend.Parse`), the records of units, which say the operators (`Quod.Datum.Unit`), the
check of code (`Quod.Datum.Check.Code`), which a line asks of its code, and the meaning of code
(`Semantics.Spec`), from which it has what a function of a unit gives, what a question is and what
the rounds of a loop are. It imports nothing of what the reader does with the tree, and
`scripts/check_layers.py` refuses it.

What is not compared here: how the characters become a tree; the vocabulary, which is the one that
the reader gives, with the kinds of oracle message that the text declares; what the players of a
protocol do; and a scheme. A text that the reader refuses may have a meaning. An operator is found
by the types of its operands as types of values, and the reader finds it by the types as they are
written: in an accepted text an operator has one function on one type of values.
-/

namespace Demonstrandum.Text

open Quod.Datum Quod.Frontend

@[expose] public section

variable {vocabulary : Vocabulary}

/-- A value with its type. -/
abbrev Value (I : Interpretation vocabulary) := GroundTy × Val I.carrier

/-- A definition or a relation of a text. A relation has two parameters, the claim and the
witness, and gives a Boolean. -/
structure Defined (I : Interpretation vocabulary) where
  /-- The types of the parameters and of the value, at static naturals. -/
  head : List Nat → Option (List GroundTy × GroundTy)
  /-- What it gives at static naturals and arguments: a value of the type in the head. -/
  gives : List Nat → List (Val I.carrier) → Process I (Val I.carrier)

/-- The names in the head of a protocol that a relation may read, at static naturals. -/
structure Head where
  naturals : List (Key × Nat)
  /-- What everyone is given, which is the claim. -/
  shared : List (Key × GroundTy)
  /-- What one role alone is given, which is the witness. -/
  own : List (Key × GroundTy)

/-- What the names of a text stand for, and its operators. -/
structure Names (I : Interpretation vocabulary) where
  /-- The operators that the units in use give, each with a function that it stands for. -/
  operators : List (Operator × Key)
  types : List (Key × (List Nat → Option GroundTy)) := []
  definitions : List (Key × Defined I) := []
  protocols : List (Key × (List Nat → Option Head)) := []
  naturals : List (Key × Nat) := []
  values : List (Key × Value I) := []

variable {I : Interpretation vocabulary}

/-- What is there, or a fault. -/
def there {α : Type} (found : Option α) : Process I α := orEnd (inScope found)

/-- The names where static naturals stand for these sizes, one for each. -/
def Names.at (names : Names I) (naturals : List Name) (sizes : List Nat) : Option (Names I) :=
  if naturals.length = sizes.length then
    some { names with naturals := (naturals.map (·.key)).zip sizes }
  else none

/-! ## Sizes and types -/

/-- **The natural that a size is.** What is taken away is there. -/
def Names.size (names : Names I) : Exp → Option Nat
  | .number _ value => some value
  | .use name [] none => names.naturals.lookup name.key
  | .group _ inner => names.size inner
  | .binary operator _ left right => do
    let left ← names.size left
    let right ← names.size right
    match operator with
    | .plus => some (left + right)
    | .minus => if right ≤ left then some (left - right) else none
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

/-- **The type that an expression is.** -/
def Names.type : Names I → Exp → Option GroundTy
  | names, .group _ inner => names.type inner
  | names, .tuple _ parts => return .tuple (← names.typesOf 0 parts)
  | names, .sequence _ item length => do
    let item ← names.type item
    return .sequence (← names.size length) fun _ => item
  | names, .family _ item index length => do
    let length ← names.size length
    return .sequence length (← collect length fun place =>
      Names.type { names with naturals := (index.key, place.val) :: names.naturals } item)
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
def Names.statics (names : Names I) (naturals : Nat) (statics : List Exp) : Option Statics :=
  return .ofTypes (← (statics.take naturals).mapM names.size) (← names.typesOf naturals statics)

/-! ## Values -/

/-- A part of a tuple. -/
def part (place : Nat) : Value I → Option (Value I)
  | (.tuple types, .tuple parts) => return (← types[place]?, ← parts[place]?)
  | _ => none

/-- An item of a sequence. -/
def item (place : Nat) : Value I → Option (Value I)
  | (.sequence length type, .sequence items) =>
    if below : place < length then return (type ⟨place, below⟩, ← items[place]?) else none
  | _ => none

/-- Whether a value is true. -/
def isTrue : Value I → Option Bool
  | (_, .bool value) => some value
  | _ => none

/-- A value of this type, or a fault. -/
def ofType (type : GroundTy) (value : Value I) : Process I (Val I.carrier) :=
  if value.1 = type then return value.2 else exit .fault

/-- A function of the units or of the language, at static arguments and values. -/
def applied (name : Key) (statics : Statics) (arguments : List (Value I)) :
    Process I (Value I) := do
  let declaration ← there (vocabulary.functionInScope? name)
  return (statics.ground declaration.result, ← orEnd (I.apply name statics (arguments.map (·.2))))

/-- A name applied to values: a definition of the text, or a function of the units. -/
def Names.apply (names : Names I) (name : Key) (statics : List Exp) (arguments : List (Value I)) :
    Process I (Value I) :=
  match names.definitions.lookup name with
  | some defined => do
    let sizes ← there (statics.mapM names.size)
    return ((← there (defined.head sizes)).2, ← defined.gives sizes (arguments.map (·.2)))
  | none => do
    let declaration ← there (vocabulary.functionInScope? name)
    applied name (← there (names.statics declaration.statics.naturals statics)) arguments

/-- Whether a function of the units is one on two values of these types. -/
def isOn (vocabulary : Vocabulary) (left right : GroundTy) (function : Key) : Bool :=
  match vocabulary.function? function with
  | some declaration => declaration.statics = ⟨0, []⟩ &&
      declaration.parameters.map (·.eval [] [] []) = [left, right]
  | none => false

/-- An operator between two values: whether they are the same data, or the function that the record
of a unit gives to the operator on values of these types. -/
def Names.operate (names : Names I) (operator : Operator) (left right : Value I) :
    Process I (Value I) :=
  if operator = .equal then applied Core.dataEq.key (.ofTypes [] [left.1]) [left, right]
  else do
    let given ← there (names.operators.find? fun given =>
      given.1 = operator && isOn vocabulary left.1 right.1 given.2)
    applied given.2 (.ofTypes [] []) [left, right]

mutual

/-- **The value of an expression.** Operands are computed in order, and `and`, `or` and `if` compute
what decides and nothing else. -/
def Names.value (names : Names I) : Exp → Process I (Value I)
  | .number _ value => return (.nat, .nat value)
  | .truth _ value => return (.bool, .bool value)
  | .string _ bytes => return (.bytes, .bytes ⟨bytes.toArray⟩)
  | .group _ inner => names.value inner
  | .use name [] none =>
    match names.naturals.lookup name.key with
    | some value => return (.nat, .nat value)
    | none => there (names.values.lookup name.key)
  | .use name statics (some arguments) => do
    names.apply name.key statics (← names.valuesOf arguments)
  | .tuple _ parts => do
    let parts ← names.valuesOf parts
    return (.tuple (parts.map (·.1)), .tuple (parts.map (·.2)))
  | .list _ items => do
    let items ← names.valuesOf items
    return (.sequence items.length fun place => items[place].1, .sequence (items.map (·.2)).toArray)
  | .part whole _ place => do there (part place (← names.value whole))
  | .item whole _ place => do
    let whole ← names.value whole
    there (item (← there (names.size place)) whole)
  | .negation _ inner => do return (.bool, .bool !(← there (isTrue (← names.value inner))))
  | .binary .and _ left right => do
    if ← there (isTrue (← names.value left)) then names.value right else return (.bool, .bool false)
  | .binary .or _ left right => do
    if ← there (isTrue (← names.value left)) then return (.bool, .bool true) else names.value right
  | .binary operator _ left right => do
    names.operate operator (← names.value left) (← names.value right)
  | .choose _ condition yes no => do
    if ← there (isTrue (← names.value condition)) then names.value yes else names.value no
  | _ => exit .fault

/-- The values of expressions, in order. -/
def Names.valuesOf (names : Names I) : List Exp → Process I (List (Value I))
  | [] => return []
  | first :: rest => return (← names.value first) :: (← names.valuesOf rest)

end

/-! ## Statements -/

/-- The names where one stands for a value from here on. -/
def Names.give (names : Names I) (name : Name) (value : Value I) : Names I :=
  { names with values := (name.key, value) :: names.values }

/-- The names where the parts of a value, from `place` on, have the names of a pattern. -/
def Names.giveParts (names : Names I) (value : Value I) :
    (place : Nat) → List Part → Option (Names I)
  | _, [] => some names
  | place, .dropped _ :: rest => names.giveParts value (place + 1) rest
  | place, .named name :: rest => do
    (names.give name (← part place value)).giveParts value (place + 1) rest

/-- The names where a value has the names of a pattern. -/
def Names.pattern (names : Names I) (value : Value I) : Pattern → Option (Names I)
  | .whole name => some (names.give name value)
  | .parts _ parts => names.giveParts value 0 parts

/-- The names that stood before others were given, each for what it stands for after them. -/
def Names.outside (before after : Names I) : Names I :=
  { before with values := before.values.filterMap fun (key, _) =>
      (after.values.lookup key).map (key, ·) }

/-- The operation that a name is of: one that a unit declares, or the query of a kind, whose name is
that of the kind and `::query`. In the key of a path a dot stands in the place of `::`. -/
def operationOf (vocabulary : Vocabulary) (name : Key) : Option OperationDecl :=
  vocabulary.operations.find? (·.key = .declared name) <|>
    (vocabulary.kinds.find? (·.key.counted key% "query" = name)).map (·.operation .query)

/-- The answer to a question at values. -/
def Names.ask (names : Names I) (name : Key) (statics : List Exp) (arguments : List (Value I)) :
    Process I (Value I) := do
  let declaration ← there (operationOf vocabulary name)
  let sizes ← there ((statics.take declaration.statics.naturals).mapM names.size)
  let types ← there (names.typesOf declaration.statics.naturals statics)
  let question ← orEnd (Operation.ofValues I declaration.key sizes types (arguments.map (·.2)))
  return ((Statics.ofTypes sizes types).ground declaration.reply,
    encode I.carrier _ (← perform question))

mutual

/-- **The names after a statement.** A loop passes the values of the names that stand before it from
round to round, and collects one value of each round. -/
def Names.after (names : Names I) : Stmt → Process I (Names I)
  | .bind _ _ pattern _ value => do there (names.pattern (← names.value value) pattern)
  | .update name value => return names.give name (← names.value value)
  | .ask pattern _ operation statics arguments => do
    let answer ← names.ask operation.key statics (← names.valuesOf arguments)
    there (names.pattern answer pattern)
  -- What a loop writes of the types of its names (`carry`) is for the reader alone.
  | .loop _ index bound _ collected body => do
    let count ← there (names.size bound)
    let (last, items) ← rounds (ι := fun _ => List (Value I)) count (fun round names => do
      let inside ← Names.afterAll
        { names with naturals := (index.key, round.val) :: names.naturals } body
      return (names.outside inside,
        ← there (collected.mapM fun (_, name) => inside.values.lookup name.key))) names
    match collected with
    | [] => return last
    | (target, _) :: _ =>
      let item (round : Fin count) : Value I := (items round).headD (.bool, .bool false)
      return last.give target
        (.sequence count fun round => (item round).1, .sequence (.ofFn fun round => (item round).2))
  | _ => exit .fault

/-- The names after statements, in order. -/
def Names.afterAll (names : Names I) : List Stmt → Process I (Names I)
  | [] => return names
  | first :: rest => do (← names.after first).afterAll rest

end

/-- What a suite gives: the value of its `return`, which stands last. -/
def Names.suite (names : Names I) : List Stmt → Process I (Value I)
  | [.result _ value] => names.value value
  | first :: rest => do (← names.after first).suite rest
  | [] => exit .fault

/-- What a body gives, of this type. A definition whose body is elsewhere (`= given`) says nothing
here. -/
def Names.body (names : Names I) (result : GroundTy) : Code → Process I (Val I.carrier)
  | .line value => do ofType result (← names.value value)
  | .suite body => do ofType result (← names.suite body)
  | .given => exit .fault

/-! ## Declarations -/

/-- **What a definition says**, where the names stand for what is declared before it. -/
def Names.definition (names : Names I) (item : DefItem) : Defined I where
  head sizes := do
    let names ← names.at item.naturals sizes
    return (← item.parameters.mapM (names.type ·.type), ← names.type item.result)
  gives sizes arguments := do
    let names ← there (names.at item.naturals sizes)
    let types ← there (item.parameters.mapM (names.type ·.type))
    let keys := item.parameters.map (·.name.key)
    Names.body { names with values := keys.zip (types.zip arguments) }
      (← there (names.type item.result)) item.code

/-- Whether everyone holds what is held so. -/
def isShared : Roles → Bool
  | .one _ => false
  | .all _ | .several _ _ => true

/-- What the head of a protocol says to a relation. -/
def Names.protocol (names : Names I) (item : ProtocolItem) (sizes : List Nat) : Option Head := do
  let names ← names.at item.naturals sizes
  let ports ← item.ports.mapM fun port => return (port, ← names.type port.type)
  let named (shared : Bool) : List (Key × GroundTy) :=
    (ports.filter (isShared ·.1.held == shared)).map fun (port, type) => (port.name.key, type)
  return ⟨names.naturals, named true, named false⟩

/-- The type of the one value that ports have: that of the port where there is one, and otherwise
the tuple of their types. -/
def together : List (Key × GroundTy) → GroundTy
  | [(_, type)] => type
  | ports => .tuple (ports.map (·.2))

/-- The value of each port in this one value. -/
def apart : List (Key × GroundTy) → Val I.carrier → Option (List (Key × Value I))
  | [(name, type)], whole => some [(name, type, whole)]
  | ports, .tuple parts => some (ports.zipWith (fun (name, type) part => (name, type, part)) parts)
  | _, _ => none

/-- **What a relation says**, where the names stand for what is declared before it. -/
def Names.relation (names : Names I) (item : RelationItem) : Defined I where
  head sizes := do
    let head ← (← names.protocols.lookup item.protocol.key) sizes
    return ([together head.shared, together head.own], .bool)
  gives
    | sizes, [claim, witness] => do
      let head ← there (do (← names.protocols.lookup item.protocol.key) sizes)
      let values := (← there (apart head.shared claim)) ++ (← there (apart head.own witness))
      Names.body { names with naturals := head.naturals, values } .bool item.code
    | _, _ => exit .fault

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
    { names with protocols := (item.name.key, names.protocol item) :: names.protocols }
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

/-! ## Code beside a text -/

/-- The types of the parameters and of the value of a definition or a relation, at static
naturals. -/
def Names.head (names : Names I) (name : Key) (sizes : List Nat) :
    Option (List GroundTy × GroundTy) := do
  (← names.definitions.lookup name).head sizes

/-- What a definition or a relation gives at static naturals and arguments. -/
def Names.gives (names : Names I) (name : Key) (sizes : List Nat)
    (arguments : List (Val I.carrier)) : Process I (Val I.carrier) := do
  (← there (names.definitions.lookup name)).gives sizes arguments

/-- The code of a definition or a relation, by its name in a text, at static naturals. -/
structure Line where
  name : Key
  code : Resolved
  sizes : List Nat := []

/-- **The code in a line means what the text says**, where the names stand for what the text
declares. The code passes its check in the vocabulary, and the line has a size for each static
natural of its signature. The head in the text has the types of the signature there, and each type
of a parameter has a value, so there is something to compare. And at all values of these types the
text and the code ask the same questions in the same order, and at the same answers they give the
same value or end alike.

Code that passes its check ends with no fault at such values (`Demonstrandum.meaning_safe`), and so
what the text says ends with none either: no line holds because both sides fail. -/
def Names.Says (names : Names I) (line : Line) : Prop :=
  let signature := line.code.signature
  let parameters := signature.parameters.map (·.eval line.sizes [] [])
  let result := signature.result.eval line.sizes [] []
  line.code.checked vocabulary = true ∧ line.sizes.length = signature.naturals ∧
    names.head line.name line.sizes = some (parameters, result) ∧
    GroundTy.hasValueAll parameters = true ∧ ∀ arguments : ElAll I.carrier parameters,
      names.gives line.name line.sizes (encodeAll I.carrier parameters arguments) =
        meaning I line.code line.sizes (encodeAll I.carrier parameters arguments)

/-- The names of the definitions and the relations that have a body in the text. -/
def defined (file : File) : List Key :=
  file.items.filterMap fun
    | .definition { code := .given, .. } => none
    | .definition item => some item.name.key
    | .relation item => some item.name.key
    | _ => none

/-- **The code of a text means what the text says.** The parser makes a tree of these characters.
Each definition with a body in the text has a line, and so has each relation. And in each line, at
every interpretation of the vocabulary and at all values of the types of the parameters, the code
means what the text says (`Names.Says`), where an operator stands for the function that these
records of units give it.

An interpretation says what the values of each primitive type are, one at least, how they are bytes
and which of the types are counted, and it gives each function of the units one on such values. This
one gives a value at all arguments, unless the declaration is guarded or the type that the function
has there is one without a value (`GroundTy.hasValue`). Nothing else is assumed of what an
interpretation gives, and no law of a unit. What it asks of the vocabulary follows from the check of
the vocabulary. That the vocabulary passes the check is part of the statement, so there is an
interpretation.

It does not say that the reader accepts the text: what a definition lists after `asks` and the words
`pub`, `mut` and `carry` are not compared. A line says nothing of other sizes than its own, and
where a loop has no round at them, nothing of its body. And no line is of a protocol, neither of a
check that is written there nor of the arguments with which it calls a definition. -/
def Says (vocabulary : Vocabulary) (records : List UnitRecord) (characters : List Nat)
    (lines : List Line) : Prop :=
  ∃ file, parse characters = .ok file ∧ (∀ name ∈ defined file, name ∈ lines.map (·.name)) ∧
    vocabulary.check = .ok () ∧ ∀ I : Interpretation vocabulary, ∀ line ∈ lines,
      (Names.ofFile (I := I) records file).Says line

end

end Demonstrandum.Text
