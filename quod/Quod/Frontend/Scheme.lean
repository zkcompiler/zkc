module

public import Quod.Frontend.Linked
public import Quod.Frontend.Relation
public import Quod.Frontend.Unit

/-!
# Schemes in a text

`scheme S of P` says what is claimed of the protocol `P` and how it is deployed. Its suite names a
relation of `P`, chooses a deployment, and states the goals. The static naturals of `P` are those of
the scheme.

**The deployment** is data that an author chooses (`Quod.Datum.DeploymentChoices`). The text names
the carrier of the proof, with the settings that the language gives each carrier, and then the uses
of units, each under a key of its own. What a unit asks of a use is in its record, which is given
beside the text: the settings, which are numbers, and what the unit leaves open, which the name of
an implementation answers. A text says each by its name, in the order of the record, and it says all
implementations of a use or none. What a use is in the deployment is the part of its unit, which the
record has: the transport of a line, a commitment, or a unit of the protocol. A commitment is used
under the key of the kind of oracle message that it serves, and holds that kind whole, as the
description of the scheme's protocol declares it. A unit that a line with `use` names stands in the
deployment at the version of that line. This compares names and versions alone, and says nothing of
a unit that no such line names. A text has no form for the capacity of a block of coins, which
closing a deployment is given, nor for a pin and a digest, which are computed.

**A goal** is a property and a bound of what a player gains. A bound is an expression over literals,
the static naturals, classes of queries, `line::queries` for the class `queries` of the use `line`,
and two sorts of numbers that no program takes as a static natural (`Quod.Datum.Number`):
`line::slot` is what the deployment gives the use `line` for its setting `slot`, and `size<T>` is
how many values the type `T` has, of which a coin can be drawn. An expression of naturals and
numbers is a natural, which `/` makes a ratio; another one is what `Quod.Datum.Error` has. A scheme
has at most one goal of each property. Whether a divisor is zero is not asked: where one is, the
bound has no value.

**A part of a bound** can have a name, in a line of its own before the goals. A goal is read with
the names in it written out (`Exp.writtenOut`). So a name stands for what its expression is, and the
data that a text gives holds neither the name nor the order of these lines.

What is proved of a scheme that is accepted is in `Quod.Frontend.Scheme.Laws`.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-! ## Settings -/

/-- The number of the setting that stands first, which has this name, and the settings after it.
`place` is where a setting that is left out is refused. -/
def numberFirst (place : Position) (key : Key) : List Setting → Except Refusal (Nat × List Setting)
  | [] => refuse place (.setting key false)
  | ⟨name, .number value⟩ :: rest =>
    if name.key = key then .ok (value, rest) else refuse name.position (.setting key false)
  | ⟨name, .string _⟩ :: _ => refuse name.position (.setting key false)

/-- The string of the setting that stands first, which has this name, and the settings after it. -/
def stringFirst (place : Position) (key : Key) :
    List Setting → Except Refusal (List UInt8 × List Setting)
  | [] => refuse place (.setting key true)
  | ⟨name, .string bytes⟩ :: rest =>
    if name.key = key then .ok (bytes, rest) else refuse name.position (.setting key true)
  | ⟨name, .number _⟩ :: _ => refuse name.position (.setting key true)

/-- The numbers of the settings that stand first, which have these names, and the settings after
them. -/
def numbersFirst (place : Position) :
    List Key → List Setting → Except Refusal (List Nat × List Setting)
  | [], settings => .ok ([], settings)
  | key :: keys, settings => do
    let (number, settings) ← numberFirst place key settings
    let (numbers, settings) ← numbersFirst place keys settings
    return (number :: numbers, settings)

/-- The name under which a use answers what a unit leaves open. -/
def _root_.Quod.Datum.Opened.setting : Opened → Key
  | .bytes => key% "hash"

/-- Nothing is left of the settings. -/
def noFurther : List Setting → Except Refusal Unit
  | [] => .ok ()
  | setting :: _ => refuse setting.name.position .settings

/-- What answers each thing that a unit leaves open, where these are the settings that are left. -/
def allAnswers (place : Position) :
    List Opened → List Setting → Except Refusal (List Implementation)
  | [], settings => do
    noFurther settings
    return []
  | opened :: others, settings => do
    let (bytes, settings) ← stringFirst place opened.setting settings
    return .named (.ofBytes ⟨bytes.toArray⟩) :: (← allAnswers place others settings)

/-- What a use answers what its unit leaves open with: each thing, or nothing at all. -/
def answers (place : Position) (opens : List Opened) (settings : List Setting) :
    Except Refusal (List Implementation) :=
  if settings.isEmpty then .ok [] else allAnswers place opens settings

/-! ## The deployment -/

/-- A use of a deployment, with what the text and the record of its unit say of it. -/
structure ReadUse where
  /-- Where the text names the unit. -/
  position : Position
  use : UnitUse
  record : UnitRecord

/-- The uses whose units have a part. -/
def ofPart (part : UnitPart) (uses : List ReadUse) : List ReadUse :=
  uses.filter (·.record.part == part)

/-- A unit stands in a deployment at the version at which the text uses it, where these are the
units that the text uses. -/
def sameVersion (place : Position) (units : List UnitName) (unit : UnitName) :
    Except Refusal Unit :=
  match units.find? fun used => used.key = unit.key && used ≠ unit with
  | some used => refuse place (.twoVersions unit.key used.version unit.version)
  | none => .ok ()

/-- A use of a unit in a deployment, where these are the kinds of oracle message of the protocol and
the units that the text uses. A commitment stands under the key of one of the kinds. The settings
and the classes of the unit have different names, so that each is one thing in a bound. -/
def readUse (kinds : List Key) (units : List UnitName) (records : List UnitRecord)
    (item : DeploymentUse) : Except Refusal ReadUse := do
  let place := item.unit.name.position
  let record ← givenUnder (·.name) records item.unit
  sameVersion place units record.name
  if ¬(record.settings ++ record.classes).Nodup then refuse place .twoSettings
  let (arguments, settings) ← numbersFirst place record.settings item.settings
  let implementations ← answers place record.opens settings
  if record.part = .commitment → item.key.key ∈ kinds then
    return ⟨place, ⟨item.key.key, record.name, arguments, implementations⟩, record⟩
  else refuse item.key.position .commitment

/-- The uses of a deployment. -/
def readUses (kinds : List Key) (units : List UnitName) (records : List UnitRecord) :
    List DeploymentUse → Except Refusal (List ReadUse)
  | [] => .ok []
  | first :: rest => do
    return (← readUse kinds units records first) :: (← readUses kinds units records rest)

/-- Uses in increasing order of their keys with one more. -/
def orderedWith (use : UnitUse) : List UnitUse → List UnitUse
  | [] => [use]
  | first :: rest =>
    if first.key.code < use.key.code then first :: orderedWith use rest else use :: first :: rest

/-- The uses of a deployment in increasing order of their keys. -/
def inOrder : List ReadUse → List UnitUse
  | [] => []
  | first :: rest => orderedWith first.use (inOrder rest)

/-- Uses as commitments, each to the kind that has its key; a use under the key of none of these
kinds is left out. -/
def committed (kinds : List KindDecl) (uses : List UnitUse) : List CommitmentUse :=
  uses.filterMap fun use => (kinds.find? (·.key = use.key)).map fun kind =>
    ⟨kind, use.unit, use.arguments, use.implementations⟩

/-- How the proof is carried, and the profile of the formats: the carrier with its settings, and the
transport of a line among the uses. -/
def readCarrier (item : DeploymentItem) (transports : List ReadUse) :
    Except Refusal (Carrier × Nat) := do
  let place := item.carrier.position
  if item.carrier.key = key% "line" then
    let (purpose, settings) ← stringFirst place key% "purpose" item.settings
    let (format, settings) ← numberFirst place key% "format" settings
    noFurther settings
    match transports with
    | [] => refuse place .transport
    | [transport] => return (.line purpose transport.use, format)
    | _ :: other :: _ => refuse other.position .transport
  else
    let some carrier :=
        if item.carrier.key = key% "transcript" then some Carrier.transcript
        else if item.carrier.key = key% "channel" then some Carrier.channel
        else none
      | refuse place (.unknown .carrier)
    let (format, settings) ← numberFirst place key% "format" item.settings
    noFurther settings
    match transports with
    | [] => return (carrier, format)
    | transport :: _ => refuse transport.position .transport

/-- **What a text chooses of a deployment**, where these are the kinds of the text, with its uses as
they are read. The commitments and the units of the protocol stand in the order of their keys,
whatever the order of the text, and no two uses have one key. -/
def readDeployment (kinds : List KindDecl) (units : List UnitName) (records : List UnitRecord)
    (item : DeploymentItem) : Except Refusal (DeploymentChoices × List ReadUse) := do
  let uses ← readUses (kinds.map (·.key)) units records item.uses
  let (carrier, format) ← readCarrier item (ofPart .transport uses)
  let choices : DeploymentChoices :=
    ⟨format, carrier, committed kinds (inOrder (ofPart .commitment uses)),
      inOrder (ofPart .protocol uses)⟩
  if choices.ordered then return (choices, uses)
  else refuse ((repeated [] (item.uses.map (·.key))).getD item.carrier.position) .twice

/-! ## The bounds -/

/-- What an expression in a bound is: a natural that is computed from the static naturals and the
numbers of the scheme, or an error. -/
inductive Amount where
  | natural (value : NatExpr)
  | error (value : Error)

/-- An amount as an error: a natural is a ratio over one. -/
def Amount.toError : Amount → Error
  | .natural value => .ratio value (.literal 1)
  | .error value => value

/-- What a bound can speak of. -/
structure BoundScope where
  environment : Environment
  /-- The static naturals of the protocol, and the names that no index in a type can have. -/
  statics : Scope
  /-- The classes of queries that the uses count, each as a bound names it: `line::queries`. -/
  classes : List Key
  /-- The arguments of the uses, each under the name that a bound has for it: `line::slot`. -/
  settings : List (Key × Number)

/-- The classes of queries that a use counts, as a bound names them. -/
def ReadUse.classes (read : ReadUse) : List Key :=
  read.record.classes.map read.use.key.counted

/-- The arguments of a use, each under the name that a bound has for it. -/
def ReadUse.settings (read : ReadUse) : List (Key × Number) :=
  read.record.settings.zipIdx.map fun (name, place) =>
    (read.use.key.counted name, .setting read.use.key place)

/-- A number in a bound, where `numbers` are those that were read before it: the parameter of its
place among them, after the static naturals. The numbers are listed once each. -/
def BoundScope.numbered (scope : BoundScope) (numbers : List Number) (number : Number) :
    Amount × List Number :=
  (.natural (.parameter (scope.statics.naturals.length + numbers.idxOf number)),
    if number ∈ numbers then numbers else numbers ++ [number])

/-- How many values a type has, as a number of a bound. A coin of the type can be drawn. -/
def BoundScope.valuesOf (scope : BoundScope) (written : Exp) : Except Refusal Number := do
  let type ← headType scope.environment scope.statics scope.statics.naturals.length written
  if type.isCoin scope.environment.vocabulary.coinType fun _ => false then return .values type
  else refuse written.position .coins

/-- What an operator makes of two amounts, where these are the places of the operator and of what
stands at its right. -/
def combined (operator : Operator) (place right : Position) :
    (first second : Amount) → Except Refusal Amount
  | .natural first, .natural second => match operator with
    | .plus => .ok (.natural (.add first second))
    | .times => .ok (.natural (.mul first second))
    | .power => .ok (.natural (.pow first second))
    | .over => .ok (.error (.ratio first second))
    | _ => refuse place .bound
  | first, second => match operator, second with
    | .plus, _ => .ok (.error (.add first.toError second.toError))
    | .times, _ => .ok (.error (.mul first.toError second.toError))
    | .over, .natural second => .ok (.error (.mul first.toError (.ratio (.literal 1) second)))
    | .over, .error _ => refuse right .divisor
    | _, _ => refuse place .bound

/-- **What an expression in a bound is**, where no name of a part stands in it, and the numbers that
were read, before it and in it. -/
def amountOf (scope : BoundScope) :
    (numbers : List Number) → Exp → Except Refusal (Amount × List Number)
  | numbers, .number _ value => .ok (.natural (.literal value), numbers)
  | numbers, .group _ inner => amountOf scope numbers inner
  | numbers, .use name [] none =>
    if name.path then
      if scope.classes.contains name.key then .ok (.error (.count name.key), numbers)
      else match scope.settings.lookup name.key with
        | some number => .ok (scope.numbered numbers number)
        | none => refuse name.position (.unknown .ofUse)
    else match scope.statics.find? name.key with
      | some natural => .ok (.natural natural.value, numbers)
      | none => refuse name.position (.unknown .part)
  | numbers, .use name statics none =>
    if name.path || name.key ≠ key% "size" then refuse name.position .bound
    else match statics with
      | [written] => do return scope.numbered numbers (← scope.valuesOf written)
      | _ => refuse name.position (.statics 1)
  | numbers, .binary operator place left right => do
    let (first, numbers) ← amountOf scope numbers left
    let (second, numbers) ← amountOf scope numbers right
    return (← combined operator place right.position first second, numbers)
  | _, other => refuse other.position .bound

/-! ## The parts of the bounds under names -/

/-- A bound with these names of parts written out: in the place of a name stands, in brackets, the
expression beside it. A type has no such name, so what stands in `size<…>` is left as it is. -/
def Exp.writtenOut (parts : List (Key × Exp)) : Exp → Exp
  | .use name [] none => match name.path, parts.lookup name.key with
    | false, some expression => .group name.position expression
    | _, _ => .use name [] none
  | .group place inner => .group place (inner.writtenOut parts)
  | .binary operator place left right =>
    .binary operator place (left.writtenOut parts) (right.writtenOut parts)
  | other => other

/-- **What the names of parts stand for**, the latest first, after these: the expression of each
line with the names before it written out. Each is read here, so that one that is no bound is
refused where it stands. -/
def readParts (scope : BoundScope) :
    List (Key × Exp) → List PartItem → Except Refusal (List (Key × Exp))
  | parts, [] => .ok parts
  | parts, first :: rest => do
    let bound := first.bound.writtenOut parts
    let _ ← amountOf scope [] bound
    readParts scope ((first.name.key, bound) :: parts) rest

/-- The names that a bound reads which are no path: of static naturals and of parts. -/
def Exp.reads : Exp → List Key
  | .use name [] none => if name.path then [] else [name.key]
  | .group _ inner => inner.reads
  | .binary _ _ left right => left.reads ++ right.reads
  | _ => []

/-- The name of the first part that neither a part after it nor a goal reads, where `read` are the
names that the goals read. -/
def unreadPart (read : List Key) : List PartItem → Option Name
  | [] => none
  | first :: rest =>
    if (rest.flatMap (·.bound.reads) ++ read).contains first.name.key then unreadPart read rest
    else some first.name

/-! ## The goals -/

/-- A goal of a scheme, whose bound can have these names of parts, and the numbers that were read,
before it and in it. -/
def readGoal (scope : BoundScope) (parts : List (Key × Exp)) (numbers : List Number)
    (item : GoalItem) : Except Refusal (Goal Resolved × List Number) := do
  let place := item.property.position
  if [Property.soundness, Property.completeness].contains item.property.key then
    let (bound, numbers) ← amountOf scope numbers (item.bound.writtenOut parts)
    return (⟨item.property.key, none, [], bound.toError⟩, numbers)
  else refuse place .property

/-- The goals of a scheme, and the numbers that were read. -/
def readGoals (scope : BoundScope) (parts : List (Key × Exp)) :
    List Number → List GoalItem → Except Refusal (List (Goal Resolved) × List Number)
  | numbers, [] => .ok ([], numbers)
  | numbers, first :: rest => do
    let (goal, numbers) ← readGoal scope parts numbers first
    let (goals, numbers) ← readGoals scope parts numbers rest
    return (goal :: goals, numbers)

/-! ## The scheme -/

/-- **The scheme that a declaration gives.** The static naturals of the protocol are in scope, so a
declaration that stands between the two and has the name of one, or a scheme of this name, is
refused at the name of the protocol. The name of a part of the bounds is new, and no index of a type
in the bounds has it. That something reads each is asked last, of bounds that are read. -/
def assemble (environment : Environment) (item : SchemeItem) : Except Refusal SchemeDefinition := do
  let place := item.protocol.position
  let some protocol := environment.protocols.find? (·.name = item.protocol.key)
    | refuse place (.unknown .protocol)
  if !protocol.results.isEmpty then refuse place .verdict
  let some stage := protocol.linked | refuse place .elsewhere
  let some relation := environment.relations.find? (·.definition.name = item.relation.key)
    | refuse item.relation.position (.unknown .relation)
  if relation.protocol ≠ protocol.name then
    refuse item.relation.position (.relationOf relation.protocol)
  let some related := relation.definition.linked | refuse item.relation.position .elsewhere
  let scope ←
    environment.scope item.name (protocol.naturals.map fun key => ⟨place, key, false⟩) .inScope
  let (choices, uses) ← readDeployment stage.source.vocabulary.kinds environment.units
    environment.records item.deployment
  let taken := item.deployment.uses.map (·.key.key) ++ scope.taken
  let named := item.parts.map (·.name)
  if let some place := repeated (protocol.naturals ++ taken) named then refuse place .used
  let bounds : BoundScope := {
    environment
    statics := { scope with taken := named.map (·.key) ++ taken }
    classes := uses.flatMap (·.classes)
    settings := uses.flatMap (·.settings) }
  let parts ← readParts bounds [] item.parts
  let (goals, numbers) ← readGoals bounds parts [] item.goals
  if let some name := unreadPart (item.goals.flatMap (·.bound.reads)) item.parts then
    refuse name.position .idle
  if (goals.map (·.property)).Nodup then
    return {
      name := item.name.key
      exported := item.exported
      protocol := protocol.name
      related := relation.definition.name
      naturals := protocol.naturals
      stages := [stage]
      relation := related
      choices
      numbers
      goals }
  else refuse ((repeated [] (item.goals.map (·.property))).getD place) .twice

end

end Quod.Frontend
