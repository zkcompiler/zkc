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
under the key of the kind that it serves, which a unit of the text declares. A text has no form for
the capacity of a block of coins, which closing a deployment is given, nor for a pin and a digest,
which are computed.

**A goal** is a property and a bound of what a player gains. A bound is an expression over the
static naturals, over classes of queries, `line::queries` for the class `queries` of the use `line`,
and over numbers. An expression of naturals alone is a natural, which `/` makes a ratio; another
one is what `Quod.Datum.Error` has.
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

/-- A use of a unit in a deployment, where these are the kinds of the text. A commitment stands
under the key of one of them. -/
def readUse (kinds : List Key) (records : List UnitRecord) (item : DeploymentUse) :
    Except Refusal ReadUse := do
  let place := item.unit.name.position
  let record ← givenUnder (·.name) records item.unit
  let (arguments, settings) ← numbersFirst place record.settings item.settings
  let implementations ← answers place record.opens settings
  if record.part = .commitment → item.key.key ∈ kinds then
    return ⟨place, ⟨item.key.key, record.name, arguments, implementations⟩, record⟩
  else refuse item.key.position (.unknown .kind)

/-- The uses of a deployment. -/
def readUses (kinds : List Key) (records : List UnitRecord) :
    List DeploymentUse → Except Refusal (List ReadUse)
  | [] => .ok []
  | first :: rest => do return (← readUse kinds records first) :: (← readUses kinds records rest)

/-- Uses in increasing order of their keys with one more. -/
def orderedWith (use : UnitUse) : List UnitUse → List UnitUse
  | [] => [use]
  | first :: rest =>
    if first.key.code < use.key.code then first :: orderedWith use rest else use :: first :: rest

/-- The uses of a deployment in increasing order of their keys. -/
def inOrder : List ReadUse → List UnitUse
  | [] => []
  | first :: rest => orderedWith first.use (inOrder rest)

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

/-- **What a text chooses of a deployment**, and the classes of queries that its uses count. The
commitments and the units of the protocol stand in the order of their keys, whatever the order of
the text, and no two uses have one key. -/
def readDeployment (kinds : List Key) (records : List UnitRecord) (item : DeploymentItem) :
    Except Refusal (DeploymentChoices × List Key) := do
  let uses ← readUses kinds records item.uses
  let (carrier, format) ← readCarrier item (ofPart .transport uses)
  let choices : DeploymentChoices :=
    ⟨format, carrier, inOrder (ofPart .commitment uses), inOrder (ofPart .protocol uses)⟩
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

/-- **The scheme that a declaration gives.** -/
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
  let (deployment, classes) ←
    readDeployment (environment.vocabulary.kinds.map (·.key)) environment.records item.deployment
  let scope := Scope.of (protocol.naturals.map fun key => ⟨place, key, false⟩)
  return {
    name := item.name.key
    exported := item.exported
    protocol := protocol.name
    related := relation.definition.name
    naturals := protocol.naturals
    stages := [stage]
    relation := related
    deployment
    goals := ← readGoals scope classes item.goals }

/-! ## A deployment that is read fits the records -/

/-- A use in a part of a deployment fits the record of its unit, but that it may answer nothing of
what the unit leaves open, and a commitment serves one of these kinds. -/
structure Fitting (kinds : List Key) (records : List UnitRecord) (part : UnitPart) (use : UnitUse)
    (record : UnitRecord) : Prop where
  found : UnitRecord.find? records use.unit = some record
  part : record.part = part
  serves : record.part = .commitment → use.key ∈ kinds
  arguments : use.arguments.length = record.settings.length
  implementations :
    use.implementations = [] ∨ use.implementations.length = record.opens.length

/-- What holds of the schemes of a file, in a vocabulary and at the records of units. -/
structure SchemeDefinition.Checked (vocabulary : Vocabulary) (records : List UnitRecord)
    (scheme : SchemeDefinition) : Prop where
  /-- A stage passes the check that the store asks of a description that it links. -/
  stages : ∀ stage ∈ scheme.stages, stage.checked vocabulary = true
  relation : InHand vocabulary scheme.relation
  /-- The uses stand in the order of their keys, and no two have one key. -/
  ordered : scheme.deployment.ordered = true
  /-- A use stands where its unit has its part, with the arguments that the unit takes, and a
  commitment under the key of a kind of the vocabulary. -/
  uses : ∀ part use, (part, use) ∈ scheme.deployment.parts →
    ∃ record, Fitting (vocabulary.kinds.map (·.key)) records part use record

theorem length_of_numbersFirst {place : Position} : ∀ {keys : List Key}
    {settings rest : List Setting} {numbers : List Nat},
    numbersFirst place keys settings = .ok (numbers, rest) → numbers.length = keys.length
  | [], _, _, _, accepted => by cases accepted; rfl
  | _ :: _, _, _, _, accepted => by
    obtain ⟨⟨number, after⟩, -, accepted⟩ := of_bind accepted
    obtain ⟨⟨numbers, left⟩, others, accepted⟩ := of_bind accepted
    cases accepted
    exact congrArg (· + 1) (length_of_numbersFirst others)

theorem length_of_allAnswers {place : Position} : ∀ {opens : List Opened}
    {settings : List Setting} {said : List Implementation},
    allAnswers place opens settings = .ok said → said.length = opens.length
  | [], _, _, accepted => by
    obtain ⟨_, -, accepted⟩ := of_bind accepted
    cases accepted
    rfl
  | _ :: _, _, _, accepted => by
    obtain ⟨⟨bytes, after⟩, -, accepted⟩ := of_bind accepted
    obtain ⟨said, others, accepted⟩ := of_bind accepted
    cases accepted
    exact congrArg (· + 1) (length_of_allAnswers others)

theorem find_of_givenUnder {α : Type} {name : α → UnitName} {entries : List α} {item : UseItem}
    {entry : α} (accepted : givenUnder name entries item = .ok entry) :
    entries.find? (fun other => name other = name entry) = some entry := by
  unfold givenUnder at accepted
  split at accepted
  next alone =>
    cases accepted
    have first := congrArg List.head? alone
    rw [List.head?_filter, List.head?_cons] at first
    have same := List.find?_some
      (p := fun entry => decide (name entry = ⟨item.name.key, item.version⟩)) first
    rw [of_decide_eq_true same]
    exact first
  · nomatch accepted
  · split at accepted <;> nomatch accepted

theorem fitting_of_readUse {kinds : List Key} {records : List UnitRecord} {item : DeploymentUse}
    {read : ReadUse} (accepted : readUse kinds records item = .ok read) :
    Fitting kinds records read.record.part read.use read.record := by
  obtain ⟨record, found, accepted⟩ := of_bind accepted
  obtain ⟨⟨arguments, settings⟩, numbers, accepted⟩ := of_bind accepted
  obtain ⟨implementations, said, accepted⟩ := of_bind accepted
  split at accepted
  case isFalse => nomatch accepted
  next serves =>
    cases accepted
    exact {
      found := find_of_givenUnder found
      part := rfl
      serves
      arguments := length_of_numbersFirst numbers
      implementations := by
        unfold answers at said
        split at said
        · cases said; exact .inl rfl
        · exact .inr (length_of_allAnswers said) }

theorem fitting_of_readUses {kinds : List Key} {records : List UnitRecord} :
    ∀ {items : List DeploymentUse} {uses : List ReadUse}, readUses kinds records items = .ok uses →
      ∀ read ∈ uses, Fitting kinds records read.record.part read.use read.record
  | [], _, accepted => by cases accepted; exact fun _ none => nomatch none
  | _ :: _, _, accepted => by
    obtain ⟨first, here, accepted⟩ := of_bind accepted
    obtain ⟨rest, others, accepted⟩ := of_bind accepted
    cases accepted
    exact List.forall_mem_cons.mpr ⟨fitting_of_readUse here, fitting_of_readUses others⟩

theorem mem_orderedWith {use other : UnitUse} : ∀ {uses : List UnitUse},
    other ∈ orderedWith use uses → other = use ∨ other ∈ uses
  | [], member => .inl (List.mem_singleton.mp member)
  | first :: rest, member => by
    unfold orderedWith at member
    split at member
    · rcases List.mem_cons.mp member with same | later
      · exact .inr (List.mem_cons.mpr (.inl same))
      · exact (mem_orderedWith later).imp_right (List.mem_cons_of_mem first)
    · exact List.mem_cons.mp member

theorem mem_inOrder {use : UnitUse} : ∀ {uses : List ReadUse},
    use ∈ inOrder uses → ∃ read ∈ uses, read.use = use
  | first :: rest, member => by
    rcases mem_orderedWith member with same | later
    · exact ⟨first, List.mem_cons_self, same.symm⟩
    · obtain ⟨read, there, same⟩ := mem_inOrder later
      exact ⟨read, List.mem_cons_of_mem first there, same⟩

theorem mem_of_readCarrier {item : DeploymentItem} {transports : List ReadUse} {carrier : Carrier}
    {format : Nat} (accepted : readCarrier item transports = .ok (carrier, format)) {use : UnitUse}
    (carried : carrier.transport? = some use) : ∃ read ∈ transports, read.use = use := by
  unfold readCarrier at accepted
  dsimp only at accepted
  split at accepted
  · obtain ⟨⟨purpose, settings⟩, -, accepted⟩ := of_bind accepted
    obtain ⟨⟨format, left⟩, -, accepted⟩ := of_bind accepted
    obtain ⟨_, -, accepted⟩ := of_bind accepted
    split at accepted
    · nomatch accepted
    · cases accepted
      cases carried
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · nomatch accepted
  · split at accepted
    case h_2 => nomatch accepted
    next found =>
      obtain ⟨⟨format, left⟩, -, accepted⟩ := of_bind accepted
      obtain ⟨_, -, accepted⟩ := of_bind accepted
      split at accepted
      · cases accepted
        split at found
        · cases found; nomatch carried
        · split at found
          · cases found; nomatch carried
          · nomatch found
      · nomatch accepted

/-- **A deployment that is read** has its uses in order, and each fits the record of its unit and
stands in the part that the record has. -/
theorem fitting_of_readDeployment {kinds : List Key} {records : List UnitRecord}
    {item : DeploymentItem} {choices : DeploymentChoices} {classes : List Key}
    (accepted : readDeployment kinds records item = .ok (choices, classes)) :
    choices.ordered = true ∧ ∀ part use, (part, use) ∈ choices.parts →
      ∃ record, Fitting kinds records part use record := by
  obtain ⟨uses, read, accepted⟩ := of_bind accepted
  obtain ⟨⟨carrier, format⟩, carried, accepted⟩ := of_bind accepted
  have fits {part : UnitPart} {use : UnitUse}
      (there : ∃ found ∈ ofPart part uses, found.use = use) :
      ∃ record, Fitting kinds records part use record := by
    obtain ⟨found, member, same⟩ := there
    obtain ⟨member, stands⟩ := List.mem_filter.mp member
    have here := fitting_of_readUses read found member
    rw [same, eq_of_beq stands] at here
    exact ⟨_, here⟩
  dsimp only at accepted
  split at accepted
  case isFalse => nomatch accepted
  next ordered =>
    cases accepted
    refine ⟨ordered, fun part use there => ?_⟩
    rcases List.mem_append.mp there with front | protocol
    · rcases List.mem_append.mp front with transport | commitment
      · obtain ⟨_, carries, same⟩ := List.mem_map.mp transport
        cases same
        exact fits (mem_of_readCarrier carried (Option.mem_toList.mp carries))
      · obtain ⟨_, member, same⟩ := List.mem_map.mp commitment
        cases same
        exact fits (mem_inOrder member)
    · obtain ⟨_, member, same⟩ := List.mem_map.mp protocol
      cases same
      exact fits (mem_inOrder member)

end

end Quod.Frontend
