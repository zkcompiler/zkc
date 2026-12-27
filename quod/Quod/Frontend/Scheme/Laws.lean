module

public import Quod.Frontend.Scheme

/-!
# What holds of a scheme in a text

A scheme that is accepted (`of_assemble`)

- holds the protocol and the relation that it names, each with everything that it calls
  (`SchemeDefinition.Of`);
- has a deployment that fits the records of the units, and goals over the static naturals of the
  protocol, the numbers of the scheme and the classes of queries that the deployment counts
  (`SchemeDefinition.Checked`). Each number is of a type of which a coin can be drawn, or an
  argument that a use of the deployment has (`Given`), and none is listed twice;
- is what its declaration says: each line of the deployment is a use, and each setting of a use
  stands in the line under the name that the record of the unit has for it (`SchemeItem.Says`). A
  line says one use (`DeploymentUse.Says.eq`).

A use holds numbers without their names, so that a number stands under the right name is a fact
about the text and the scheme together, and none about the scheme alone.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-! ## Statements -/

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

/-! ### What a text says of it -/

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

/-! ## The settings that are read -/

theorem settings_of_numberFirst {place : Position} {key : Key} {settings rest : List Setting}
    {number : Nat} (accepted : numberFirst place key settings = .ok (number, rest)) :
    settings.map Setting.held = (key, .inl number) :: rest.map Setting.held := by
  unfold numberFirst at accepted
  split at accepted
  · nomatch accepted
  · split at accepted
    next same => cases accepted; rw [← same]; rfl
    · nomatch accepted
  · nomatch accepted

theorem settings_of_stringFirst {place : Position} {key : Key} {settings rest : List Setting}
    {bytes : List UInt8} (accepted : stringFirst place key settings = .ok (bytes, rest)) :
    settings.map Setting.held =
      (key, .inr (.ofBytes ⟨bytes.toArray⟩)) :: rest.map Setting.held := by
  unfold stringFirst at accepted
  split at accepted
  · nomatch accepted
  · split at accepted
    next same => cases accepted; rw [← same]; rfl
    · nomatch accepted
  · nomatch accepted

theorem eq_of_noFurther {settings : List Setting} (accepted : noFurther settings = .ok ()) :
    settings = [] := by
  cases settings with
  | nil => rfl
  | cons => nomatch accepted

/-- The numbers that are read are as many as the names, and each stands under its name. -/
theorem settings_of_numbersFirst {place : Position} : ∀ {keys : List Key}
    {settings rest : List Setting} {numbers : List Nat},
    numbersFirst place keys settings = .ok (numbers, rest) → numbers.length = keys.length ∧
      settings.map Setting.held = keys.zip (numbers.map .inl) ++ rest.map Setting.held
  | [], _, _, _, accepted => by cases accepted; exact ⟨rfl, rfl⟩
  | _ :: _, _, _, _, accepted => by
    obtain ⟨⟨number, after⟩, first, accepted⟩ := of_bind accepted
    obtain ⟨⟨numbers, left⟩, others, accepted⟩ := of_bind accepted
    cases accepted
    obtain ⟨many, said⟩ := settings_of_numbersFirst others
    refine ⟨congrArg (· + 1) many, ?_⟩
    rw [settings_of_numberFirst first, said]
    rfl

theorem settings_of_allAnswers {place : Position} : ∀ {opens : List Opened}
    {settings : List Setting} {said : List Implementation},
    allAnswers place opens settings = .ok said → said.length = opens.length ∧
      settings.map Setting.held =
        (opens.map (·.setting)).zip (said.map fun | .named function => .inr function)
  | [], _, _, accepted => by
    obtain ⟨_, ended, accepted⟩ := of_bind accepted
    cases accepted
    cases eq_of_noFurther ended
    exact ⟨rfl, rfl⟩
  | _ :: _, _, _, accepted => by
    obtain ⟨⟨bytes, after⟩, first, accepted⟩ := of_bind accepted
    obtain ⟨said, others, accepted⟩ := of_bind accepted
    cases accepted
    obtain ⟨many, there⟩ := settings_of_allAnswers others
    refine ⟨congrArg (· + 1) many, ?_⟩
    rw [settings_of_stringFirst first, there]
    rfl

theorem settings_of_answers {place : Position} {opens : List Opened} {settings : List Setting}
    {said : List Implementation} (accepted : answers place opens settings = .ok said) :
    (said = [] ∨ said.length = opens.length) ∧ settings.map Setting.held =
      (opens.map (·.setting)).zip (said.map fun | .named function => .inr function) := by
  unfold answers at accepted
  split at accepted
  next none =>
    cases accepted
    refine ⟨.inl rfl, ?_⟩
    rw [List.isEmpty_iff.mp none, List.map_nil, List.map_nil, List.zip_nil_right]
  · exact (settings_of_allAnswers accepted).imp_left .inr

/-! ## The uses that are read -/

theorem find_of_givenUnder {α : Type} {name : α → UnitName} {entries : List α} {item : UseItem}
    {entry : α} (accepted : givenUnder name entries item = .ok entry) :
    name entry = ⟨item.name.key, item.version⟩ ∧
      entries.find? (fun other => name other = name entry) = some entry := by
  unfold givenUnder at accepted
  split at accepted
  next alone =>
    cases accepted
    have first := congrArg List.head? alone
    rw [List.head?_filter, List.head?_cons] at first
    have same := of_decide_eq_true (List.find?_some
      (p := fun entry => decide (name entry = ⟨item.name.key, item.version⟩)) first)
    rw [same]
    exact ⟨rfl, first⟩
  · nomatch accepted
  · split at accepted <;> nomatch accepted

theorem version_of_sameVersion {place : Position} {units : List UnitName} {unit : UnitName}
    (accepted : sameVersion place units unit = .ok ()) :
    ∀ used ∈ units, used.key = unit.key → used = unit := by
  unfold sameVersion at accepted
  split at accepted
  · nomatch accepted
  next absent =>
    intro used member same
    have passes := List.find?_eq_none.mp absent used member
    simpa [same] using passes

/-- A use that is read fits the record of its unit, and the line says it. -/
theorem fitting_of_readUse {kinds : List Key} {units : List UnitName} {records : List UnitRecord}
    {line : DeploymentUse} {read : ReadUse}
    (accepted : readUse kinds units records line = .ok read) :
    Fitting kinds units records read.record.part read.use read.record ∧
      line.Says records read.use := by
  obtain ⟨record, found, accepted⟩ := of_bind accepted
  obtain ⟨_, version, accepted⟩ := of_bind accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  obtain ⟨⟨arguments, settings⟩, numbers, accepted⟩ := of_bind accepted
  obtain ⟨implementations, said, accepted⟩ := of_bind accepted
  obtain ⟨named, found⟩ := find_of_givenUnder found
  obtain ⟨many, numbers⟩ := settings_of_numbersFirst numbers
  obtain ⟨all, said⟩ := settings_of_answers said
  split at accepted
  case isFalse => nomatch accepted
  next serves =>
    cases accepted
    exact ⟨⟨found, version_of_sameVersion version, rfl, serves, many, all⟩, rfl, named.symm,
      record, found, many, all, by rw [numbers, said]; rfl⟩

/-- Each use that is read is said by a line, and each line is read as a use. -/
theorem fitting_of_readUses {kinds : List Key} {units : List UnitName}
    {records : List UnitRecord} : ∀ {lines : List DeploymentUse} {uses : List ReadUse},
      readUses kinds units records lines = .ok uses →
      (∀ read ∈ uses, Fitting kinds units records read.record.part read.use read.record ∧
        ∃ line ∈ lines, line.Says records read.use) ∧
      ∀ line ∈ lines, ∃ read ∈ uses, line.Says records read.use
  | [], _, accepted => by
    cases accepted
    exact ⟨fun _ none => (List.not_mem_nil none).elim, fun _ none => (List.not_mem_nil none).elim⟩
  | first :: _, _, accepted => by
    obtain ⟨read, here, accepted⟩ := of_bind accepted
    obtain ⟨rest, others, accepted⟩ := of_bind accepted
    cases accepted
    obtain ⟨fits, says⟩ := fitting_of_readUse here
    obtain ⟨before, after⟩ := fitting_of_readUses others
    constructor
    · refine List.forall_mem_cons.mpr
        ⟨⟨fits, first, List.mem_cons_self, says⟩, fun read there => ?_⟩
      obtain ⟨fits, line, inside, says⟩ := before read there
      exact ⟨fits, line, List.mem_cons_of_mem _ inside, says⟩
    · refine List.forall_mem_cons.mpr ⟨⟨read, List.mem_cons_self, says⟩, fun line there => ?_⟩
      obtain ⟨read, inside, says⟩ := after line there
      exact ⟨read, List.mem_cons_of_mem _ inside, says⟩

theorem mem_orderedWith {use other : UnitUse} : ∀ {uses : List UnitUse},
    other ∈ orderedWith use uses ↔ other = use ∨ other ∈ uses
  | [] => by rw [orderedWith, List.mem_singleton, or_iff_left List.not_mem_nil]
  | first :: rest => by
    unfold orderedWith
    split
    · rw [List.mem_cons, mem_orderedWith, List.mem_cons]
      exact or_left_comm
    · exact List.mem_cons

theorem mem_inOrder {use : UnitUse} : ∀ {uses : List ReadUse},
    use ∈ inOrder uses ↔ use ∈ uses.map (·.use)
  | [] => Iff.rfl
  | first :: rest => by rw [inOrder, mem_orderedWith, mem_inOrder, List.map_cons, List.mem_cons]

/-- Commitments hold kinds that are given. -/
theorem kind_of_committed {kinds : List KindDecl} {uses : List UnitUse} {commitment : CommitmentUse}
    (member : commitment ∈ committed kinds uses) : commitment.kind ∈ kinds := by
  obtain ⟨use, -, is⟩ := List.mem_filterMap.mp member
  obtain ⟨kind, found, rfl⟩ := Option.map_eq_some_iff.mp is
  exact List.mem_of_find?_eq_some found

/-- Uses under keys of the kinds are the uses of the commitments that they are. -/
theorem uses_committed {kinds : List KindDecl} : ∀ {uses : List UnitUse},
    (∀ use ∈ uses, use.key ∈ kinds.map (·.key)) → (committed kinds uses).map (·.use) = uses
  | [], _ => rfl
  | use :: rest, served => by
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp served
    obtain ⟨kind, inside, same⟩ := List.mem_map.mp here
    obtain ⟨other, found⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome (p := fun kind : KindDecl => decide (kind.key = use.key)).mpr
        ⟨kind, inside, decide_eq_true same⟩)
    have key : other.key = use.key := of_decide_eq_true
      (List.find?_some (p := fun kind : KindDecl => decide (kind.key = use.key)) found)
    have rest := uses_committed others
    unfold committed at rest ⊢
    rw [List.filterMap_cons, found, Option.map_some, List.map_cons, rest]
    refine congrArg (· :: _) ?_
    unfold CommitmentUse.use
    rw [key]

/-- The carrier that is read is said with its settings, and its transport is the one among the
uses. -/
theorem of_readCarrier {item : DeploymentItem} {transports : List ReadUse} {carrier : Carrier}
    {format : Nat} (accepted : readCarrier item transports = .ok (carrier, format)) :
    item.carrier.key = carrier.name ∧
      (∀ commitments uses, item.settings.map Setting.held =
        DeploymentChoices.settings ⟨format, carrier, commitments, uses⟩) ∧
      carrier.transport?.toList = transports.map (·.use) := by
  unfold readCarrier at accepted
  dsimp only at accepted
  split at accepted
  next line =>
    obtain ⟨⟨purpose, settings⟩, first, accepted⟩ := of_bind accepted
    obtain ⟨⟨format, left⟩, second, accepted⟩ := of_bind accepted
    obtain ⟨_, ended, accepted⟩ := of_bind accepted
    cases eq_of_noFurther ended
    split at accepted
    · nomatch accepted
    · cases accepted
      refine ⟨line, fun _ _ => ?_, rfl⟩
      rw [settings_of_stringFirst first, settings_of_numberFirst second]
      rfl
    · nomatch accepted
  · split at accepted
    case h_2 => nomatch accepted
    next found =>
      obtain ⟨⟨format, left⟩, second, accepted⟩ := of_bind accepted
      obtain ⟨_, ended, accepted⟩ := of_bind accepted
      cases eq_of_noFurther ended
      split at accepted
      · cases accepted
        have said := settings_of_numberFirst second
        split at found
        next transcript => cases found; exact ⟨transcript, fun _ _ => said, rfl⟩
        · split at found
          next channel => cases found; exact ⟨channel, fun _ _ => said, rfl⟩
          · nomatch found
      · nomatch accepted

/-- A part of a deployment holds the uses that are read whose unit has this part. -/
theorem mem_ofPart {part : UnitPart} {use : UnitUse} {uses : List ReadUse} :
    use ∈ (ofPart part uses).map (·.use) ↔
      ∃ read ∈ uses, read.record.part = part ∧ read.use = use := by
  simp [ofPart, and_assoc]

/-- **A deployment that is read**: each use that it has in a part is one that is read, of a unit
with this part, each use that is read is in the deployment, and each kind of the deployment is one
of the protocol's. -/
theorem of_readDeployment {kinds : List KindDecl} {units : List UnitName}
    {records : List UnitRecord} {item : DeploymentItem} {choices : DeploymentChoices}
    {uses : List ReadUse}
    (accepted : readDeployment kinds units records item = .ok (choices, uses)) :
    readUses (kinds.map (·.key)) units records item.uses = .ok uses ∧ choices.ordered = true ∧
      item.carrier.key = choices.carrier.name ∧
      item.settings.map Setting.held = choices.settings ∧
      (∀ part use, (part, use) ∈ choices.parts ↔
        ∃ read ∈ uses, read.record.part = part ∧ read.use = use) ∧
      ∀ kind ∈ choices.kinds, kind ∈ kinds := by
  obtain ⟨uses, read, accepted⟩ := of_bind accepted
  obtain ⟨⟨carrier, format⟩, carried, accepted⟩ := of_bind accepted
  obtain ⟨name, settings, transport⟩ := of_readCarrier carried
  dsimp only at accepted
  split at accepted
  case isFalse => nomatch accepted
  next ordered =>
    cases accepted
    have served : (committed kinds (inOrder (ofPart .commitment uses))).map (·.use) =
        inOrder (ofPart .commitment uses) := by
      refine uses_committed fun use member => ?_
      obtain ⟨one, there, part, rfl⟩ := mem_ofPart.mp (mem_inOrder.mp member)
      exact ((fitting_of_readUses read).1 one there).1.serves part
    refine ⟨read, ordered, name, settings _ _, fun part use => ?_, fun kind member => ?_⟩
    · rw [← mem_ofPart]
      have held : (committed kinds (inOrder (ofPart .commitment uses))).map
          (fun commitment => (UnitPart.commitment, commitment.use)) =
          (inOrder (ofPart .commitment uses)).map (UnitPart.commitment, ·) :=
        List.map_map.symm.trans (congrArg (List.map (UnitPart.commitment, ·)) served)
      simp only [DeploymentChoices.parts, held, transport, List.mem_append, List.mem_map,
        Prod.mk.injEq, mem_inOrder]
      cases part <;> simp
    · obtain ⟨commitment, inside, rfl⟩ := List.mem_map.mp member
      exact kind_of_committed inside

/-- **What a deployment that is read gives a bound**: its uses are those that are read, it counts
their classes, and it has each argument that a bound can name. -/
theorem given_of_readDeployment {kinds : List KindDecl} {units : List UnitName}
    {records : List UnitRecord} {item : DeploymentItem} {choices : DeploymentChoices}
    {uses : List ReadUse}
    (accepted : readDeployment kinds units records item = .ok (choices, uses)) :
    (∀ use, use ∈ choices.all ↔ ∃ read ∈ uses, read.use = use) ∧
      (∀ key ∈ uses.flatMap (·.classes), choices.counts records key = true) ∧
      ∀ (vocabulary : Vocabulary) (naturals : Nat), ∀ entry ∈ uses.flatMap (·.settings),
        Given vocabulary naturals choices entry.2 := by
  obtain ⟨each, -, -, -, parts, -⟩ := of_readDeployment accepted
  obtain ⟨fits, -⟩ := fitting_of_readUses each
  have all : ∀ use, use ∈ choices.all ↔ ∃ read ∈ uses, read.use = use := by
    intro use
    constructor
    · intro member
      obtain ⟨⟨part, _⟩, there, rfl⟩ := List.mem_map.mp member
      obtain ⟨read, inside, -, same⟩ := (parts _ _).mp there
      exact ⟨read, inside, same⟩
    · rintro ⟨read, inside, same⟩
      exact List.mem_map.mpr ⟨_, (parts _ _).mpr ⟨read, inside, rfl, same⟩, rfl⟩
  refine ⟨all, fun key member => ?_, fun _ _ entry member => ?_⟩
  · obtain ⟨read, there, counted⟩ := List.mem_flatMap.mp member
    refine List.any_eq_true.mpr ⟨read.use, (all _).mpr ⟨read, there, rfl⟩, ?_⟩
    rw [(fits read there).1.found]
    exact List.contains_iff_mem.mpr counted
  · obtain ⟨read, there, held⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨_, place⟩, inside, rfl⟩ := List.mem_map.mp held
    have below := (List.mem_zipIdx inside).2.1
    rw [Nat.zero_add, ← (fits read there).1.arguments] at below
    exact .setting ((all _).mpr ⟨read, there, rfl⟩) below

/-! ## The bounds that are read -/

theorem Valued.literal {naturals : Nat} (value : Nat) : Valued naturals (.literal value) :=
  fun _ _ => ⟨value, rfl⟩

theorem Valued.parameter {naturals place : Nat} (inside : place < naturals) :
    Valued naturals (.parameter place) :=
  fun _ many => ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside many)⟩

theorem Valued.add {naturals : Nat} {left right : NatExpr} (first : Valued naturals left)
    (second : Valued naturals right) : Valued naturals (.add left right) := by
  intro values many
  obtain ⟨one, here⟩ := first values many
  obtain ⟨other, there⟩ := second values many
  exact ⟨one + other, by simp [NatExpr.eval?, here, there]⟩

theorem Valued.mul {naturals : Nat} {left right : NatExpr} (first : Valued naturals left)
    (second : Valued naturals right) : Valued naturals (.mul left right) := by
  intro values many
  obtain ⟨one, here⟩ := first values many
  obtain ⟨other, there⟩ := second values many
  exact ⟨one * other, by simp [NatExpr.eval?, here, there]⟩

theorem Valued.pow {naturals : Nat} {left right : NatExpr} (first : Valued naturals left)
    (second : Valued naturals right) : Valued naturals (.pow left right) := by
  intro values many
  obtain ⟨one, here⟩ := first values many
  obtain ⟨other, there⟩ := second values many
  exact ⟨one ^ other, by simp [NatExpr.eval?, here, there]⟩

theorem Valued.mono {naturals more : Nat} (few : naturals ≤ more) {value : NatExpr}
    (valued : Valued naturals value) : Valued more value :=
  fun values many => valued values (Nat.le_trans few many)

theorem Bound.mono {naturals more : Nat} (few : naturals ≤ more) {counted : Key → Prop} :
    ∀ {error : Error}, Bound naturals counted error → Bound more counted error
  | _, .ratio top bottom => .ratio (top.mono few) (bottom.mono few)
  | _, .count known => .count known
  | _, .add left right => .add (left.mono few) (right.mono few)
  | _, .mul left right => .mul (left.mono few) (right.mono few)

/-- `Bound` of what an expression in a bound is. -/
def Amount.Bounds (naturals : Nat) (counted : Key → Prop) : Amount → Prop
  | .natural value => Valued naturals value
  | .error value => Bound naturals counted value

section

variable {naturals : Nat} {counted : Key → Prop}

theorem Amount.Bounds.toError :
    ∀ {amount : Amount}, amount.Bounds naturals counted → Bound naturals counted amount.toError
  | .natural _, valued => .ratio valued (.literal 1)
  | .error _, bound => bound

theorem Amount.Bounds.mono {more : Nat} (few : naturals ≤ more) :
    ∀ {amount : Amount}, amount.Bounds naturals counted → amount.Bounds more counted
  | .natural _, valued => Valued.mono few valued
  | .error _, bound => Bound.mono few bound

theorem bounds_of_combined {operator : Operator} {place right : Position} :
    ∀ {first second amount : Amount}, first.Bounds naturals counted →
      second.Bounds naturals counted → combined operator place right first second = .ok amount →
        amount.Bounds naturals counted
  | .natural _, .natural _, _, one, other, accepted => by
    cases operator <;> cases accepted
    · exact Valued.add one other
    · exact Valued.mul one other
    · exact Bound.ratio one other
    · exact Valued.pow one other
  | .natural _, .error _, _, one, other, accepted => by
    cases operator <;> cases accepted
    · exact .add one.toError other
    · exact .mul one.toError other
  | .error _, .natural _, _, one, other, accepted => by
    cases operator <;> cases accepted
    · exact .add one other.toError
    · exact .mul one other.toError
    · exact .mul one (.ratio (.literal 1) other)
  | .error _, .error _, _, one, other, accepted => by
    cases operator <;> cases accepted
    · exact .add one other
    · exact .mul one other

end

/-- The static naturals of a declaration have values, whatever they are. -/
theorem valued_of_scope {environment : Environment} {name : Name} {naturals : List Name}
    {rule : Key → Rule} {scope : Scope}
    (accepted : environment.scope name naturals rule = .ok scope) :
    scope.naturals.length = naturals.length ∧
      ∀ natural ∈ scope.naturals, Valued naturals.length natural.value := by
  unfold Environment.scope at accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  · cases accepted
    refine ⟨by simp [Scope.of], fun natural member => ?_⟩
    obtain ⟨⟨named, place⟩, there, same⟩ := List.mem_map.mp member
    cases same
    have inside := (List.mem_zipIdx there).2.1
    rw [Nat.zero_add] at inside
    exact .parameter inside

/-- **What holds where a bound is read**: a static natural is over the static naturals, and what a
use gives is counted or given by the deployment. -/
structure BoundScope.Over (scope : BoundScope) (choices : DeploymentChoices)
    (counted : Key → Prop) : Prop where
  statics : ∀ natural ∈ scope.statics.naturals,
    Valued scope.statics.naturals.length natural.value
  classes : ∀ key ∈ scope.classes, counted key
  settings : ∀ entry ∈ scope.settings,
    Given scope.environment.vocabulary scope.statics.naturals.length choices entry.2

/-- What holds of the numbers that were read: each is one that a scheme over this deployment can
have, and is listed once. -/
structure BoundScope.Lists (scope : BoundScope) (choices : DeploymentChoices)
    (numbers : List Number) : Prop where
  given : ∀ number ∈ numbers,
    Given scope.environment.vocabulary scope.statics.naturals.length choices number
  once : numbers.Nodup

/-- What a reading of a bound gives, after these numbers were read: no fewer numbers, of which the
same holds, and an amount over the static naturals and the numbers. -/
structure BoundScope.Reads (scope : BoundScope) (choices : DeploymentChoices) (counted : Key → Prop)
    (numbers : List Number) (read : Amount × List Number) : Prop where
  lists : scope.Lists choices read.2
  more : numbers.length ≤ read.2.length
  bounds : read.1.Bounds (scope.statics.naturals.length + read.2.length) counted

section

variable {scope : BoundScope} {choices : DeploymentChoices} {counted : Key → Prop}

theorem given_of_valuesOf {written : Exp} {number : Number}
    (accepted : scope.valuesOf written = .ok number) :
    Given scope.environment.vocabulary scope.statics.naturals.length choices number := by
  obtain ⟨type, head, accepted⟩ := of_bind accepted
  obtain ⟨_, taken, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨_, -, head⟩ := of_bind head
  split at head
  case isFalse => nomatch head
  next forms =>
    cases head
    unfold Environment.takes at taken
    split at taken
    case h_1 => nomatch taken
    next coin =>
      have both := List.find?_eq_none.mp coin _ List.mem_cons_self
      simp only [TypeClass.admitsWritten, Bool.not_eq_true', Bool.not_eq_false,
        Bool.and_eq_true] at both
      exact .values forms both.2

theorem mem_of_lookup {α : Type} {key : Key} {value : α} :
    ∀ {entries : List (Key × α)}, entries.lookup key = some value → (key, value) ∈ entries
  | (other, _) :: rest, found => by
    rw [List.lookup_cons] at found
    split at found
    next same =>
      cases found
      exact eq_of_beq same ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup found)

/-- A number that is read stands among those that were read, once. -/
theorem BoundScope.Lists.numbered {numbers : List Number} (lists : scope.Lists choices numbers)
    {number : Number}
    (given : Given scope.environment.vocabulary scope.statics.naturals.length choices number) :
    scope.Reads choices counted numbers (scope.numbered numbers number) := by
  unfold BoundScope.numbered
  split
  next member =>
    exact ⟨lists, Nat.le_refl _,
      Valued.parameter (Nat.add_lt_add_left (List.idxOf_lt_length_of_mem member) _)⟩
  next fresh =>
    refine ⟨⟨fun other member => ?_, ?_⟩, by simp, Valued.parameter ?_⟩
    · rcases List.mem_append.mp member with old | new
      · exact lists.given other old
      · exact List.mem_singleton.mp new ▸ given
    · exact List.nodup_append.mpr ⟨lists.once, by simp,
        fun _ old _ new same => fresh (List.mem_singleton.mp new ▸ same ▸ old)⟩
    · rw [List.idxOf_eq_length fresh]
      simp

/-- **An expression in a bound that is read** is over the static naturals, the numbers that were
read and the classes of the deployment. -/
theorem reads_of_amountOf (over : scope.Over choices counted) {numbers : List Number}
    {bound : Exp} : ∀ {read : Amount × List Number}, scope.Lists choices numbers →
      amountOf scope numbers bound = .ok read → scope.Reads choices counted numbers read := by
  fun_induction amountOf scope numbers bound with
  | case1 => intro _ lists accepted; cases accepted; exact ⟨lists, Nat.le_refl _, .literal _⟩
  | case2 _ _ _ inner => exact inner
  | case3 _ _ _ known =>
    intro _ lists accepted
    cases accepted
    exact ⟨lists, Nat.le_refl _, .count (over.classes _ (List.contains_iff_mem.mp known))⟩
  | case4 _ _ _ _ _ found =>
    intro _ lists accepted
    cases accepted
    exact lists.numbered (over.settings _ (mem_of_lookup found))
  | case6 _ _ _ _ found =>
    intro _ lists accepted
    cases accepted
    exact ⟨lists, Nat.le_refl _,
      Valued.mono (Nat.le_add_right _ _) (over.statics _ (List.mem_of_find?_eq_some found))⟩
  | case9 =>
    intro _ lists accepted
    obtain ⟨number, given, accepted⟩ := of_bind accepted
    cases accepted
    exact lists.numbered (given_of_valuesOf given)
  | case11 _ _ _ _ _ first second =>
    intro _ lists accepted
    obtain ⟨⟨_, between⟩, left, accepted⟩ := of_bind accepted
    obtain ⟨⟨_, after⟩, right, accepted⟩ := of_bind accepted
    obtain ⟨_, both, accepted⟩ := of_bind accepted
    cases accepted
    obtain ⟨lists, few, one⟩ := first lists left
    obtain ⟨lists, more, other⟩ := second _ lists right
    exact ⟨lists, Nat.le_trans few more,
      bounds_of_combined (one.mono (Nat.add_le_add_left more _)) other both⟩
  | _ => intro _ _ accepted; nomatch accepted

/-- A goal that is read has the property that the text names, and is over what is in scope and the
numbers that were read. -/
theorem goals_of_readGoals (over : scope.Over choices counted) {parts : List (Key × Exp)} :
    ∀ {items : List GoalItem} {numbers after : List Number} {goals : List (Goal Resolved)},
      scope.Lists choices numbers → readGoals scope parts numbers items = .ok (goals, after) →
        items.map (·.property.key) = goals.map (·.property) ∧ scope.Lists choices after ∧
        numbers.length ≤ after.length ∧
        ∀ goal ∈ goals, goal.construction = none ∧ goal.reductions = [] ∧
          Bound (scope.statics.naturals.length + after.length) counted goal.error
  | [], _, _, _, lists, accepted => by
    cases accepted
    exact ⟨rfl, lists, Nat.le_refl _, fun _ none => (List.not_mem_nil none).elim⟩
  | first :: _, _, _, _, lists, accepted => by
    obtain ⟨⟨goal, _⟩, here, accepted⟩ := of_bind accepted
    obtain ⟨⟨rest, _⟩, others, accepted⟩ := of_bind accepted
    cases accepted
    unfold readGoal at here
    dsimp only at here
    split at here
    case isFalse => nomatch here
    obtain ⟨⟨amount, _⟩, bound, here⟩ := of_bind here
    cases here
    obtain ⟨lists, few, amount⟩ := reads_of_amountOf over lists bound
    obtain ⟨names, lists, more, before⟩ := goals_of_readGoals over lists others
    exact ⟨congrArg (first.property.key :: ·) names, lists, Nat.le_trans few more,
      List.forall_mem_cons.mpr
        ⟨⟨rfl, rfl, amount.toError.mono (Nat.add_le_add_left more _)⟩, before⟩⟩

end

/-! ## A scheme that is accepted -/

/-- **What an accepted declaration gives**: a scheme that it says, of the protocol and the relation
that it names, whose deployment and goals are checked. That its code is checked follows from what
holds of the protocols and the relations. -/
theorem of_assemble {environment : Environment} {item : SchemeItem} {made : SchemeDefinition}
    (accepted : assemble environment item = .ok made) :
    item.Says environment.records made ∧ made.Of environment.protocols environment.relations ∧
      ((∀ stage ∈ made.stages, ProtocolInHand environment.vocabulary stage) →
        InHand environment.vocabulary made.relation →
          made.Checked environment.vocabulary environment.units environment.records) := by
  unfold assemble at accepted
  dsimp only at accepted
  split at accepted
  case h_2 => nomatch accepted
  next protocol found =>
    split at accepted
    · nomatch accepted
    split at accepted
    case h_2 => nomatch accepted
    next stage whole =>
      split at accepted
      case h_2 => nomatch accepted
      next relation there =>
        split at accepted
        · nomatch accepted
        next of =>
          split at accepted
          case h_2 => nomatch accepted
          next related linked =>
            obtain ⟨scope, named, accepted⟩ := of_bind accepted
            obtain ⟨⟨choices, uses⟩, read, accepted⟩ := of_bind accepted
            dsimp only at accepted
            split at accepted
            · nomatch accepted
            obtain ⟨parts, -, accepted⟩ := of_bind accepted
            obtain ⟨⟨goals, _⟩, bounds, accepted⟩ := of_bind accepted
            dsimp only at accepted
            split at accepted
            · nomatch accepted
            split at accepted
            case isFalse => nomatch accepted
            next properties =>
              cases accepted
              obtain ⟨each, ordered, carrier, settings, parts, kinds⟩ := of_readDeployment read
              obtain ⟨all, counts, arguments⟩ := given_of_readDeployment read
              obtain ⟨fits, lines⟩ := fitting_of_readUses each
              obtain ⟨many, valued⟩ := valued_of_scope named
              rw [List.length_map] at many valued
              obtain ⟨names, lists, -, goals⟩ := goals_of_readGoals (choices := choices)
                (counted := (choices.counts environment.records ·))
                ⟨many.symm ▸ valued, counts, arguments _ _⟩
                ⟨fun _ none => (List.not_mem_nil none).elim, List.nodup_nil⟩ bounds
              have here := List.find?_some found
              have other := List.find?_some there
              refine ⟨⟨rfl, rfl, (of_decide_eq_true here).symm, (of_decide_eq_true other).symm,
                carrier, settings, ?_, ?_, names⟩, ⟨?_, ?_⟩, ?_⟩
              · intro use member
                obtain ⟨read, there, same⟩ := (all use).mp member
                obtain ⟨-, line, inside, says⟩ := fits read there
                exact ⟨line, inside, same ▸ says⟩
              · intro line inside
                obtain ⟨read, there, says⟩ := lines line inside
                exact ⟨read.use, (all _).mpr ⟨read, there, rfl⟩, says⟩
              · exact ⟨protocol, List.mem_of_find?_eq_some found, rfl, rfl, stage, whole, rfl⟩
              · exact ⟨relation, List.mem_of_find?_eq_some there, rfl,
                  Decidable.not_not.mp of, linked⟩
              · intro stages relation
                refine ⟨stages, relation, ordered, fun part use member => ?_, fun kind held => ?_,
                  properties, many ▸ lists.given, lists.once, many ▸ goals⟩
                · obtain ⟨read, there, same, rfl⟩ := (parts part use).mp member
                  rw [Scheme.kinds, declaredKinds, List.flatMap_singleton]
                  exact ⟨read.record, same ▸ (fits read there).1⟩
                · rw [Scheme.kinds, declaredKinds, List.flatMap_singleton]
                  exact kinds kind held

end

end Quod.Frontend
