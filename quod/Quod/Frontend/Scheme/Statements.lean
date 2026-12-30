module

public import Quod.Frontend.Linked
public import Quod.Frontend.Scheme

/-!
# What is stated of a scheme in a text

`SchemeDefinition.Checked` says what holds of a scheme by itself: its deployment fits the records of
the units, and its goals are over the static naturals of the protocol, the numbers of the scheme and
the classes of queries that the deployment counts. `SchemeDefinition.Of` says that it holds the
protocol and the relation that it names. `SchemeItem.Says` says that it is what its declaration
says.

A use holds numbers without their names, so that a number stands under the right name is a fact
about the text and the scheme together, and none about the scheme alone.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-! ## A scheme and its deployment -/

/-- A use in a part of a deployment fits the record of its unit, but that it may answer nothing of
what the unit leaves open, and a commitment serves one of these kinds. Where the unit is one of
these, which a text uses, it is at the version of the text. -/
structure Fitting (kinds : List Key) (units : List UnitName) (records : List UnitRecord)
    (part : UnitPart) (use : UnitUse) (record : UnitRecord) : Prop where
  found : UnitRecord.find? records use.unit = some record
  version : ∀ used ∈ units, used.key = use.unit.key → used = use.unit
  part : record.part = part
  serves : record.part = .commitment → use.key ∈ kinds
  arguments : use.arguments.length = record.settings.length
  implementations :
    use.implementations = [] ∨ use.implementations.length = record.opens.length

/-- Whether a use of a deployment counts this class of queries: a class of its unit, under the key
of the use. -/
def _root_.Quod.Datum.DeploymentChoices.counts (choices : DeploymentChoices)
    (records : List UnitRecord) (counted : Key) : Bool :=
  choices.all.any fun use => (UnitRecord.find? records use.unit).any fun record =>
    (record.classes.map use.key.counted).contains counted

/-- **What a number of a scheme is of**, over so many static naturals: a type of which a coin can be
drawn, or an argument that a use of the deployment has. -/
inductive Given (vocabulary : Vocabulary) (naturals : Nat) (choices : DeploymentChoices) :
    Number → Prop
  | values {type : Ty} : vocabulary.forms naturals [] 0 type = true →
    type.isCoin vocabulary.coinType (fun _ => false) = true →
      Given vocabulary naturals choices (.values type)
  | setting {use : UnitUse} {position : Nat} : use ∈ choices.all →
    position < use.arguments.length → Given vocabulary naturals choices (.setting use.key position)

/-- Whether a natural has a value wherever there are so many naturals, or more: those of a scheme
are its static naturals, and after them its numbers. -/
def Valued (naturals : Nat) (value : NatExpr) : Prop :=
  ∀ values : List Nat, naturals ≤ values.length → ∃ result, value.eval? values [] = some result

/-- **The errors that a bound of a text stands for**, over so many naturals and the classes of
queries that `counted` holds of. Each natural in it has a value at all of them, so the error has one
wherever no divisor is zero. -/
inductive Bound (naturals : Nat) (counted : Key → Prop) : Error → Prop
  | ratio {top bottom : NatExpr} : Valued naturals top → Valued naturals bottom →
    Bound naturals counted (.ratio top bottom)
  | count {queries : Key} : counted queries → Bound naturals counted (.count queries)
  | add {left right : Error} : Bound naturals counted left → Bound naturals counted right →
    Bound naturals counted (.add left right)
  | mul {left right : Error} : Bound naturals counted left → Bound naturals counted right →
    Bound naturals counted (.mul left right)

/-- What holds of the schemes of a file, in its vocabulary and at the records of units. -/
structure SchemeDefinition.Checked (vocabulary : Vocabulary) (units : List UnitName)
    (records : List UnitRecord) (scheme : SchemeDefinition) : Prop where
  /-- A stage passes the check of a description in hand, and declares what it mentions and nothing
  else. -/
  stages : ∀ stage ∈ scheme.stages, ProtocolInHand vocabulary stage
  relation : InHand vocabulary scheme.relation
  /-- The uses stand in the order of their keys, and no two have one key. -/
  ordered : scheme.choices.ordered = true
  /-- A use stands where its unit has its part, with the arguments that the unit takes, a commitment
  under the key of a kind that the protocol declares, and a unit that the file uses at the version
  of the file. -/
  uses : ∀ part use, (part, use) ∈ scheme.choices.parts →
    ∃ record, Fitting (scheme.kinds.map (·.key)) units records part use record
  /-- A commitment holds a kind that the protocol declares. -/
  kinds : ∀ kind ∈ scheme.choices.kinds, kind ∈ scheme.kinds
  /-- No two goals are of one property. -/
  properties : (scheme.goals.map (·.property)).Nodup
  /-- Each number is one that a scheme over this deployment can have. -/
  numbers : ∀ number ∈ scheme.numbers,
    Given vocabulary scheme.naturals.length scheme.choices number
  /-- No number is listed twice. -/
  once : scheme.numbers.Nodup
  /-- A goal names no algorithm, and its error is over the static naturals of the scheme, its
  numbers and the classes that its deployment counts. -/
  goals : ∀ goal ∈ scheme.goals, goal.construction = none ∧ goal.reductions = [] ∧
    Bound (scheme.naturals.length + scheme.numbers.length)
      (scheme.choices.counts records ·) goal.error

/-- **A scheme holds the one protocol and the relation that it names**, each with everything that it
calls, where these are the protocols and the relations of its file. Its static naturals are those of
the protocol, and the relation is of the protocol. -/
structure SchemeDefinition.Of (protocols : List ProtocolDefinition) (relations : List Relation)
    (scheme : SchemeDefinition) : Prop where
  protocol : ∃ protocol ∈ protocols, protocol.name = scheme.protocol ∧
    protocol.naturals = scheme.naturals ∧
      ∃ stage, protocol.linked = some stage ∧ scheme.stages = [stage]
  relation : ∃ relation ∈ relations, relation.definition.name = scheme.related ∧
    relation.protocol = scheme.protocol ∧ relation.definition.linked = some scheme.relation

/-- The same beside more declarations. -/
theorem SchemeDefinition.Of.mono {protocols others : List ProtocolDefinition}
    {relations further : List Relation} {scheme : SchemeDefinition}
    (of : scheme.Of protocols relations) (more : protocols ⊆ others) (most : relations ⊆ further) :
    scheme.Of others further where
  protocol := of.protocol.imp fun _ => And.imp_left (more ·)
  relation := of.relation.imp fun _ => And.imp_left (most ·)

/-! ## What a text says of it -/

/-- What a setting is given, as a deployment holds it: a number, or the key of a string. -/
def SettingValue.held : SettingValue → Nat ⊕ Key
  | .number value => .inl value
  | .string bytes => .inr (.ofBytes ⟨bytes.toArray⟩)

/-- A setting as its name and what it is given. -/
def Setting.held (setting : Setting) : Key × (Nat ⊕ Key) := (setting.name.key, setting.value.held)

/-- The settings of a use of a unit with this record, each under its name in the record: the
numbers, and then what answers each thing that the unit leaves open, where the use says it. -/
def settingsOf (record : UnitRecord) (use : UnitUse) : List (Key × (Nat ⊕ Key)) :=
  record.settings.zip (use.arguments.map .inl) ++
    (record.opens.map (·.setting)).zip
      (use.implementations.map fun | .named function => .inr function)

/-- **A line of a deployment says a use**: its key, its unit at its version, and its settings, each
under the name that the record of the unit has for it. The use has as many numbers as the record has
names, and answers each thing that the unit leaves open or none, so it holds nothing that the line
does not say. -/
structure DeploymentUse.Says (records : List UnitRecord) (line : DeploymentUse) (use : UnitUse) :
    Prop where
  key : line.key.key = use.key
  unit : (⟨line.unit.name.key, line.unit.version⟩ : UnitName) = use.unit
  settings : ∃ record, UnitRecord.find? records use.unit = some record ∧
    use.arguments.length = record.settings.length ∧
    (use.implementations = [] ∨ use.implementations.length = record.opens.length) ∧
    line.settings.map Setting.held = settingsOf record use

/-- The name of a carrier in a text. -/
def _root_.Quod.Datum.Carrier.name : Carrier → Key
  | .transcript => key% "transcript"
  | .channel => key% "channel"
  | .line _ _ => key% "line"

/-- The settings that the language gives a carrier. -/
def _root_.Quod.Datum.DeploymentChoices.settings (choices : DeploymentChoices) :
    List (Key × (Nat ⊕ Key)) :=
  let format := (key% "format", .inl choices.format)
  match choices.carrier with
  | .line purpose _ => [(key% "purpose", .inr (.ofBytes ⟨purpose.toArray⟩)), format]
  | _ => [format]

/-- **A declaration says a scheme**: the names, the properties of the goals, the carrier with its
settings, and the uses of units, where each use is said by a line and each line says a use. -/
structure SchemeItem.Says (records : List UnitRecord) (item : SchemeItem)
    (scheme : SchemeDefinition) : Prop where
  name : item.name.key = scheme.name
  exported : item.exported = scheme.exported
  protocol : item.protocol.key = scheme.protocol
  relation : item.relation.key = scheme.related
  carrier : item.deployment.carrier.key = scheme.choices.carrier.name
  settings : item.deployment.settings.map Setting.held = scheme.choices.settings
  uses : ∀ use ∈ scheme.choices.all, ∃ line ∈ item.deployment.uses, line.Says records use
  lines : ∀ line ∈ item.deployment.uses, ∃ use ∈ scheme.choices.all, line.Says records use
  goals : item.goals.map (·.property.key) = scheme.goals.map (·.property)

/-- **A line says one use.** -/
theorem DeploymentUse.Says.eq {records : List UnitRecord} {line : DeploymentUse}
    {use other : UnitUse} (says : line.Says records use) (also : line.Says records other) :
    use = other := by
  obtain ⟨key, unit, record, found, many, all, settings⟩ := says
  obtain ⟨key', unit', record', found', many', all', settings'⟩ := also
  rw [← unit] at found
  rw [← unit'] at found'
  cases found.symm.trans found'
  have few {said : List Implementation} (all : said = [] ∨ said.length = record.opens.length) :
      said.length ≤ record.opens.length := by
    rcases all with rfl | all
    · exact Nat.zero_le _
    · exact Nat.le_of_eq all
  have same := settings.symm.trans settings'
  unfold settingsOf at same
  obtain ⟨numbers, answers⟩ := List.append_inj same (by simp [many, many'])
  have arguments := congrArg (List.map Prod.snd) numbers
  have implementations := congrArg (List.map Prod.snd) answers
  rw [List.map_snd_zip (by simp [many]), List.map_snd_zip (by simp [many']),
    List.map_inj_right (fun _ _ => Sum.inl.inj)] at arguments
  rw [List.map_snd_zip (by simp [few all]), List.map_snd_zip (by simp [few all']),
    List.map_inj_right (fun | .named _, .named _, same => congrArg _ (Sum.inr.inj same))]
    at implementations
  cases use
  cases other
  cases key.symm.trans key'
  cases unit.symm.trans unit'
  cases arguments
  cases implementations
  rfl

end

end Quod.Frontend
