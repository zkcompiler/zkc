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
under the key of a kind of the text, and holds that kind whole. A unit that a line with `use` names
stands in the deployment at the version of that line. This compares names and versions alone, and
says nothing of a unit that no such line names. A text has no form for the capacity of a block of
coins, which closing a deployment is given, nor for a pin and a digest, which are computed.

**A goal** is a property and a bound of what a player gains. A bound is an expression over the
static naturals, over classes of queries, `line::queries` for the class `queries` of the use `line`,
and over numbers. An expression of naturals alone is a natural, which `/` makes a ratio; another
one is what `Quod.Datum.Error` has. A scheme has at most one goal of each property. Whether a
divisor is zero is not asked: at naturals at which one is, the bound has no value.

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

/-- A use of a unit in a deployment, where these are the kinds of the text and the units that the
text uses. A commitment stands under the key of one of the kinds. -/
def readUse (kinds : List Key) (units : List UnitName) (records : List UnitRecord)
    (item : DeploymentUse) : Except Refusal ReadUse := do
  let place := item.unit.name.position
  let record ← givenUnder (·.name) records item.unit
  sameVersion place units record.name
  let (arguments, settings) ← numbersFirst place record.settings item.settings
  let implementations ← answers place record.opens settings
  if record.part = .commitment → item.key.key ∈ kinds then
    return ⟨place, ⟨item.key.key, record.name, arguments, implementations⟩, record⟩
  else refuse item.key.position (.unknown .kind)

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

/-- **What a text chooses of a deployment**, where these are the kinds of the text, and the classes
of queries that its uses count. The commitments and the units of the protocol stand in the order of
their keys, whatever the order of the text, and no two uses have one key. -/
def readDeployment (kinds : List KindDecl) (units : List UnitName) (records : List UnitRecord)
    (item : DeploymentItem) : Except Refusal (DeploymentChoices × List Key) := do
  let uses ← readUses (kinds.map (·.key)) units records item.uses
  let (carrier, format) ← readCarrier item (ofPart .transport uses)
  let choices : DeploymentChoices :=
    ⟨format, carrier, committed kinds (inOrder (ofPart .commitment uses)),
      inOrder (ofPart .protocol uses)⟩
  if choices.ordered then
    return (choices, uses.flatMap fun read => read.record.classes.map read.use.key.counted)
  else refuse ((repeated [] (item.uses.map (·.key))).getD item.carrier.position) .twice

/-! ## The goals -/

/-- What an expression in a bound is: a natural that is computed from the static naturals, or an
error. -/
inductive Amount where
  | natural (value : NatExpr)
  | error (value : Error)

/-- An amount as an error: a natural is a ratio over one. -/
def Amount.toError : Amount → Error
  | .natural value => .ratio value (.literal 1)
  | .error value => value

/-- **What an expression in a bound is**, over static naturals and classes of queries. -/
def amountOf (scope : Scope) (classes : List Key) : Exp → Except Refusal Amount
  | .number _ value => .ok (.natural (.literal value))
  | .group _ inner => amountOf scope classes inner
  | .use name [] none =>
    if name.path then
      if classes.contains name.key then .ok (.error (.count name.key))
      else refuse name.position (.unknown .queries)
    else match scope.find? name.key with
      | some natural => .ok (.natural natural.value)
      | none => refuse name.position (.unknown .natural)
  | .binary operator place left right => do
    let first ← amountOf scope classes left
    let second ← amountOf scope classes right
    match operator, first, second with
    | .plus, .natural first, .natural second => return .natural (.add first second)
    | .plus, _, _ => return .error (.add first.toError second.toError)
    | .times, .natural first, .natural second => return .natural (.mul first second)
    | .times, _, _ => return .error (.mul first.toError second.toError)
    | .power, .natural first, .natural second => return .natural (.pow first second)
    | .over, .natural first, .natural second => return .error (.ratio first second)
    | .over, .error first, .natural second =>
      return .error (.mul first (.ratio (.literal 1) second))
    | .over, _, .error _ => refuse right.position .divisor
    | _, _, _ => refuse place .bound
  | other => refuse other.position .bound

/-- A goal of a scheme. -/
def readGoal (scope : Scope) (classes : List Key) (item : GoalItem) :
    Except Refusal (Goal Resolved) := do
  let place := item.property.position
  if [Property.soundness, Property.completeness].contains item.property.key then
    let bound ← amountOf scope classes item.bound
    return { property := item.property.key, construction := none, error := bound.toError }
  else refuse place .property

/-- The goals of a scheme. -/
def readGoals (scope : Scope) (classes : List Key) :
    List GoalItem → Except Refusal (List (Goal Resolved))
  | [] => .ok []
  | first :: rest => do
    return (← readGoal scope classes first) :: (← readGoals scope classes rest)

/-! ## The scheme -/

/-- **The scheme that a declaration gives.** The static naturals of the protocol are in scope, so a
declaration that stands between the two and has the name of one, or a scheme of this name, is
refused at the name of the protocol. -/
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
  let (deployment, classes) ← readDeployment environment.vocabulary.kinds environment.units
    environment.records item.deployment
  let goals ← readGoals scope classes item.goals
  if (goals.map (·.property)).Nodup then
    return {
      name := item.name.key
      exported := item.exported
      protocol := protocol.name
      related := relation.definition.name
      naturals := protocol.naturals
      stages := [stage]
      relation := related
      deployment
      goals }
  else refuse ((repeated [] (item.goals.map (·.property))).getD place) .twice

end

end Quod.Frontend
