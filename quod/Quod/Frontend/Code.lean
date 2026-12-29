module

public import Quod.Frontend.Linked
public import Quod.Frontend.Value

/-!
# Definitions in a text

A definition is a list of statements that ends with `return`. A loop carries the `mut` names that
its body updates and collects one name of each round.

What a loop gives is fixed by the text:

- The carried state is the one name that the loop updates, the tuple of several in the order in
  which they are declared, or the empty tuple where it updates none. A type that changes from
  round to round is written after `carry`, over the index: the type before the round `i`.
- The sequences that the body reads at the index, `xs[i]`, are given to the round item by item, in
  the order in which the text reads them. They have as many items as the loop has rounds.
- The item of the round is the collected name, or the empty tuple where the loop collects none.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-! ## What a loop's body mentions -/

mutual

/-- The names that a statement updates, at any depth. -/
def Stmt.updates : Stmt → List Key
  | .update name _ => [name.key]
  | .block _ body | .loop _ _ _ _ _ body => Stmt.updatesOf body
  | _ => []

/-- The names that statements update, at any depth. -/
def Stmt.updatesOf : List Stmt → List Key
  | [] => []
  | first :: rest => first.updates ++ Stmt.updatesOf rest

end

mutual

/-- The names of the sequences that an expression reads at an index, in the order of the text. -/
def Exp.readAt (index : Key) : Exp → List Name
  | .item (.use name [] none) _ (.use place [] none) =>
    if place.key = index then [name] else []
  | .item whole _ place => whole.readAt index ++ place.readAt index
  | .use _ _ (some arguments) => Exp.readAtOf index arguments
  | .group _ inner | .part inner _ _ | .negation _ inner => inner.readAt index
  | .tuple _ parts | .list _ parts => Exp.readAtOf index parts
  | .binary _ _ left right => left.readAt index ++ right.readAt index
  | .choose _ condition yes no =>
    condition.readAt index ++ yes.readAt index ++ no.readAt index
  | .number _ _ | .truth _ _ | .string _ _ | .use _ _ none | .sequence _ _ _
  | .family _ _ _ _ => []

/-- The same for expressions in order. -/
def Exp.readAtOf (index : Key) : List Exp → List Name
  | [] => []
  | first :: rest => first.readAt index ++ Exp.readAtOf index rest

end

mutual

/-- The expressions that a statement computes with, at any depth. -/
def Stmt.expressions : Stmt → List Exp
  | .bind _ _ _ _ value | .update _ value | .send _ value _ _ _ _ | .guard _ _ value
  | .result _ value => [value]
  | .ask _ _ _ _ arguments | .call _ _ _ _ arguments _ => arguments
  | .check _ _ body | .block _ body | .loop _ _ _ _ _ body => Stmt.expressionsOf body
  | .sample _ _ _ | .draw _ _ _ _ => []

/-- The same for statements in order. -/
def Stmt.expressionsOf : List Stmt → List Exp
  | [] => []
  | first :: rest => first.expressions ++ Stmt.expressionsOf rest

end

/-- The first of the names under each key. -/
def firstOfEach : (before : List Key) → List Name → List Name
  | _, [] => []
  | before, name :: rest =>
    if before.contains name.key then firstOfEach before rest
    else name :: firstOfEach (name.key :: before) rest

/-! ## Names for values -/

/-- The type of what a name stands for. -/
def typeOfPart : Ty → List Nat → Option Ty
  | type, [] => some type
  | .tuple types, part :: rest =>
    match types[part]? with
    | some type => typeOfPart type rest
    | none => none
  | _, _ :: _ => none

/-- Give the parts of a tuple their names. -/
def giveParts (binding : Binding) : List Part → (place : Nat) → Elab Unit
  | [], _ => return ()
  | .dropped _ :: rest, place => giveParts binding rest (place + 1)
  | .named name :: rest, place => do
    fresh name
    bindName name.key { binding with path := binding.path ++ [place] }
    owe name
    giveParts binding rest (place + 1)

/-- Give a value the names of a pattern. `named` says that the value has a name, so that another
one makes no statement. -/
def give (pattern : Pattern) (binding : Binding) (named : Bool) : Elab Unit := do
  match pattern with
  | .whole name =>
    fresh name
    bindName name.key binding
    if named then owe name
  | .parts position parts =>
    match typeOfPart (← typeAt binding.level) binding.path with
    | some (.tuple types) =>
      if types.length ≠ parts.length then reject position (.parts types.length)
      if named && parts.all (·.names.isEmpty) then reject position .idle
      giveParts binding parts 0
    | _ => reject position .tuple

/-- An expression without the brackets around it. -/
def Exp.bare : Exp → Exp
  | .group _ inner => inner.bare
  | other => other

/-- What an expression gives a name to: what the name stands for where it is the name of a value,
and the value that it computes where it is not. The answer says which. The item that a round is
given has a name, that of the sequence at the index. In a protocol the new name is of the role
that computes here. -/
def Site.source (site : Site) (value : Exp) : Elab (Binding × Bool) := do
  let role := site.frame.bind (·.who)
  let state : State ← get
  let found : Option (Name × Binding) := match value.bare with
    | .use name [] none => (state.names.find? (·.1 = name.key)).map fun entry => (name, entry.2)
    | .item sequence _ index => state.roundItem? sequence index
    | _ => none
  match found with
  | some (name, binding) =>
    site.mayRead name.position binding
    read name.key
    return ({ binding with role }, true)
  | none => return ({ level := ← site.value value, role }, false)

/-- The state where a `mut` name is updated. -/
def State.updating (state : State) (key : Key) : State :=
  { state with
    mutables := state.mutables.map fun entry =>
      ⟨entry.name, entry.updated || entry.name.key = key⟩ }

/-- `x := e`. -/
def Site.update (site : Site) (name : Name) (value : Exp) : Elab Unit := do
  if !(← get).mutables.any (·.name.key = name.key) then reject name.position .fixed
  let (binding, named) ← site.source value
  let state ← get
  match state.unread.find? (·.key = name.key) with
  | some first => reject first.position .idle
  | none =>
    match state.names.find? (·.1 = name.key) with
    | some (_, before) =>
      if before.level = binding.level && before.path = binding.path then
        reject name.position .idle
    | none => reject name.position (.unknown .value)
    set (state.updating name.key)
    bindName name.key binding
    if named then owe name

/-! ## Loops -/

/-- Several values as one: the value itself where there is one, and the tuple of the others. -/
def Site.together (site : Site) (position : Position) : List Nat → Elab Nat
  | [level] => return level
  | levels => site.tuple position levels

/-- What the carried names stand for, where the state is the part `path` of a value. -/
def carriedNames (keys : List Key) (level : Nat) (path : List Nat) : List (Key × Binding) :=
  match keys with
  | [key] => [(key, { level, path })]
  | keys => keys.zipIdx.map fun (key, place) => (key, { level, path := path ++ [place] })

/-- The items that a round is given, of the sequences of these names, from the level `base` on. -/
def roundItems (index : Key) (base : Nat) (sequences : List (Key × Binding)) :
    List (Key × Key × Binding) :=
  sequences.zipIdx.map fun ((key, binding), place) =>
    (key, index, { binding with level := base + place })

/-- The value of what a name stands for, computed by whoever holds it. -/
def Site.settled (site : Site) (position : Position) (key : Key) : Elab Nat := do
  let binding ← lookup ⟨position, key, false⟩
  if binding.path.isEmpty then return binding.level
  (← site.holder position binding).follow position binding.path binding.level

/-- The type of a carried name between two rounds: the one that the text writes, or the one that
the name has before the loop. -/
def Site.betweenRounds (site : Site) (inside : Scope) (carried : List Typed) (key : Key)
    (before : Ty) : Except Refusal Ty :=
  match carried.find? (·.name.key = key) with
  | some typed => typeOf site.environment inside typed.type
  | none => .ok (before.lift 2 0)

/-- The place at which the type of a carried name is refused: the name in `carry`, or the loop. -/
def carriedPlace (position : Position) (carried : List Typed) (key : Key) : Position :=
  match carried.find? (·.name.key = key) with
  | some typed => typed.name.position
  | none => position

/-- The values of names before a loop of `bound` rounds, and the types that they have between two
rounds. -/
def Site.starts (site : Site) (position : Position) (inside : Scope) (bound : Size)
    (carried : List Typed) : List Key → Elab (List Nat × List Ty)
  | [] => return ([], [])
  | key :: rest => do
    let level ← site.settled position key
    let before ← typeAt level
    let type ← site.betweenRounds inside carried key before
    let place := carriedPlace position carried key
    if !loopFits bound type then reject place (.largeCarried mostExponent)
    if type.atRound (.literal 0) bound ≠ before then reject place .between
    let (levels, types) ← site.starts position inside bound carried rest
    return (level :: levels, type :: types)

/-- The values of the carried names after a round. -/
def Site.ends (site : Site) (position : Position) (carried : List Typed) :
    List Key → List Ty → Elab (List Nat)
  | key :: keys, type :: types => do
    let level ← site.settled position key
    if (← typeAt level) ≠ type.atNext then reject (carriedPlace position carried key) .between
    return level :: (← site.ends position carried keys types)
  | _, _ => return []

/-- The sequences that a loop gives to its rounds item by item: those of the names that have a
value before the loop and as many items as the loop has rounds. Each is with what the name stands
for and the type of the items. -/
def Site.over (site : Site) (bound : Size) (changed : List Key) :
    List Name → Elab (List (Key × Binding × Ty))
  | [] => return []
  | name :: rest => do
    if changed.contains name.key then reject name.position .changing
    match (← get).names.find? (·.1 = name.key) with
    | none => site.over bound changed rest
    | some (_, binding) =>
      match typeOfPart (← typeAt binding.level) binding.path with
      | some (.sequence item length) =>
        if length = bound then
          let level ← site.settled name.position name.key
          return (name.key, { level, role := binding.role }, item) ::
            (← site.over bound changed rest)
        else site.over bound changed rest
      | _ => site.over bound changed rest

/-- The `mut` names that the body of a loop updates, in the order in which they are declared. What
`carry` lists is among them. -/
def carriedKeys (carried : List Typed) (body : List Stmt) : Elab (List Key) := do
  let updated := Stmt.updatesOf body
  let changed := ((← get).mutables.map (·.name.key)).filter updated.contains
  match carried.find? fun typed => !changed.contains typed.name.key with
  | some typed => reject typed.name.position .notCarried
  | none => return changed

/-- The names of the sequences that the body of a loop reads at its index, each once. -/
def readInRounds (index : Key) (body : List Stmt) : List Name :=
  firstOfEach [] ((Stmt.expressionsOf body).flatMap (Exp.readAt index))

/-- A loop, whose body is elaborated by `run`. -/
def Site.loop (site : Site) (position : Position) (index : Name) (bound : Exp)
    (carried : List Typed) (collected : List (Name × Name)) (body : List Stmt)
    (run : Elab Unit) : Elab Unit := do
  fresh index
  let before ← get
  let count ← static (sizeOf · bound)
  let changed ← carriedKeys carried body
  if changed.isEmpty && collected.isEmpty then reject position .idleLoop
  if let _ :: (second, _) :: _ := collected then reject second.position .oneCollected
  -- The state before the first round, and the sequences that are given item by item.
  let (levels, types) ←
    site.starts position (before.statics.under index.key count false) count carried changed
  let initial ← if changed.isEmpty then site.unit position else site.together position levels
  let state := match types with
    | [type] => type
    | types => .tuple types
  let over : List (Key × Binding × Ty) ← site.over count changed (readInRounds index.key body)
  let outer ← get
  let start ← placeOf initial
  let places ← placesOf (over.map (·.2.1.level))
  -- The round: the items, and the state nearest.
  let base := outer.context.length
  let given := base + over.length
  let sequences : List (Key × Binding) := over.map fun (key, binding, _) => (key, binding)
  let items : List Ty := (over.map (·.2.2)).reverse
  set { outer with
    scope := outer.scope.under index.key count true
    indices := outer.indices + 2
    context :=
      state.atCarried :: (items ++ outer.context.map (Ty.lift 2 0))
    names := carriedNames changed given [] ++ outer.names
    items := roundItems index.key base sequences ++ outer.items
    statements := [] }
  run
  let last ← if changed.isEmpty then pure given else do
    site.together position (← site.ends position carried changed types)
  let kept ← match collected with
    | (_, source) :: _ => site.named source
    | [] => site.unit position
  let item ← typeAt kept
  let pair ← site.tuple position [last, kept]
  leave outer
  let inner ← get
  let made := Body.mk inner.statements.reverse (← placeOf pair)
  set { outer with
    mutables := inner.mutables.take outer.mutables.length
    unread := inner.unread
    slots := inner.slots
    asked := inner.asked }
  let level ← site.make position (.loop (.tuple [state.atRound count (.literal 0),
    .sequence item count]) count state start places item made)
  modify fun state => { state with names := carriedNames changed level [0] ++ state.names }
  if let (target, _) :: _ := collected then
    fresh target
    bindName target.key { level, path := [1] }

/-! ## Statements -/

/-- A definition has no roles. -/
def noRoles : Option Roles → Elab Unit
  | none => return ()
  | some roles => reject roles.position .noRoles

mutual

/-- A statement of a definition. -/
def Site.statement (site : Site) : Stmt → Elab Unit
  | .bind _ mutable pattern held value => do
    noRoles held
    let (binding, named) ← site.source value
    give pattern binding named
    if mutable then
      modify fun state => { state with
        mutables := state.mutables ++ pattern.names.map fun name => ⟨name, false⟩ }
  | .update name value => site.update name value
  | .ask pattern held operation statics arguments => do
    noRoles held
    give pattern { level := ← site.ask operation statics arguments } false
  | .loop position index bound carried collected body =>
    site.loop position index bound carried collected body (site.statements body)
  | .result position _ => reject position .returnLast
  | other => reject other.position .ofProtocol

/-- Statements of a definition, in order. -/
def Site.statements (site : Site) : List Stmt → Elab Unit
  | [] => return ()
  | first :: rest => do
    site.statement first
    site.statements rest

end

/-- The value of an expression, which has the type that the head says. -/
def Site.gives (site : Site) (result : Ty) (value : Exp) : Elab Nat := do
  let level ← site.value value
  if (← typeAt level) ≠ result then reject value.position .gives
  return level

/-- The value that a suite gives, whose last statement is `return`. -/
def Site.suite (site : Site) (position : Position) (body : List Stmt)
    (last : Exp → Elab Nat := site.value) : Elab Nat := do
  match body.getLast? with
  | some (.result _ value) =>
    site.statements body.dropLast
    last value
  | some other => reject other.position .noReturn
  | none => reject position .noReturn

/-- The value of the body of a definition, where the body is here. -/
def Site.body (site : Site) (position : Position) (result : Ty) : Code → Option (Elab Nat)
  | .given => none
  | .line value => some (site.gives result value)
  | .suite body => some (site.suite position body (site.gives result))

/-! ## Definitions -/

/-- The types of parameters, whose names are of nothing else. That two parameters have two names
is a rule of the tree. -/
def parameterTypes (environment : Environment) (scope : Scope) (naturals : Nat) :
    List Typed → Except Refusal (List Ty)
  | [] => .ok []
  | typed :: rest => do
    if scope.uses typed.name.key then refuse typed.name.position .used
    return (← headType environment scope naturals typed.type) ::
      (← parameterTypes environment scope naturals rest)

/-- The operations that `asks` lists. -/
def Environment.operationsOf (environment : Environment) :
    List Name → Except Refusal (List OperationKey)
  | [] => .ok []
  | name :: rest => do
    return (← environment.operation name).key :: (← environment.operationsOf rest)

/-- The operations of a body that asks `asked` under a head that lists `keys`: the listed ones in
their order, which are then what the body asks, and with no list what the body asks. -/
def interfaceOf (name : Name) (listed : List Name) (keys asked : List OperationKey) :
    Except Refusal (List OperationKey) :=
  match (listed.zip keys).find? fun (_, key) => !asked.contains key with
  | some (extra, _) => refuse extra.position .asks
  | none =>
    if listed.isEmpty then .ok asked
    else if asked.all keys.contains then .ok keys
    else refuse name.position .asks

/-- The names in the head of a definition, and whether it is marked with `pub`. -/
structure Head where
  name : Name
  exported : Bool
  naturals : List Key
  parameters : List Key

/-- The names in the head of a declaration with `def`. -/
def DefItem.head (item : DefItem) : Head where
  name := item.name
  exported := item.exported
  naturals := item.naturals.map (·.key)
  parameters := item.parameters.map (·.name.key)

/-- A definition with its code, which declares what it mentions and nothing else (`Def.least`), and
passes the datum's check of code. -/
def checkedDefinition (environment : Environment) (head : Head) (code : Def)
    (calls : List Key) : Except Refusal Definition :=
  let code := code.least
  match code.check with
  | .error why => refuse head.name.position (.check why)
  | .ok _ =>
    (environment.link head.name.position code calls).map fun linked => {
      name := head.name.key
      exported := head.exported
      naturals := head.naturals
      parameters := head.parameters
      signature := code.signature
      code := some code
      calls
      linked }

/-- The definition of a body that is elaborated from the state `start`. The operations of the
signature are those that the head lists. -/
def defineBody (environment : Environment) (head : Head) (signature : Signature)
    (listed : List Name) (start : State) (body : Elab Nat) : Except Refusal Definition := do
  let (level, state) ← body.run start
  let _ ← (leave start).run state
  let asked ← interfaceOf head.name listed signature.interface.keys state.asked
  let code := state.code environment.vocabulary { signature with interface := ⟨asked, []⟩ } level
  match calledNames (state.slots.map (·.1)) with
  | some calls => checkedDefinition environment head code calls
  | none => refuse head.name.position (.check (.type "what is called"))

/-- A definition whose code is given elsewhere. -/
def givenDefinition (head : Head) (signature : Signature) : Definition where
  name := head.name.key
  exported := head.exported
  naturals := head.naturals
  parameters := head.parameters
  signature := signature
  code := none
  calls := []
  linked := none

/-- **The definition that a declaration gives.** -/
def define (environment : Environment) (item : DefItem) : Except Refusal Definition := do
  let naturals := item.naturals.length
  let scope ← environment.scope item.name item.naturals
  let parameters ← parameterTypes environment scope naturals item.parameters
  let result ← headType environment scope naturals item.result
  let keys ← environment.operationsOf item.asks
  let site : Site := ⟨environment, naturals, none⟩
  let start := State.start scope ((item.parameters.map (·.name.key)).zip parameters)
  let signature : Signature := ⟨naturals, parameters, result, ⟨keys, []⟩⟩
  match site.body item.name.position result item.code with
  | none => return givenDefinition item.head signature
  | some body => defineBody environment item.head signature item.asks start body

end

end Quod.Frontend
