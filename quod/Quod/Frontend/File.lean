module

public import Quod.Frontend.Code
public import Quod.Frontend.Kind
public import Quod.Frontend.Parse
public import Quod.Frontend.Relation
public import Quod.Frontend.Scheme.Laws

/-!
# From a text to its declarations

`elaborateWith` reads a text beside what the units that it can use declare and beside records of
units, which say the operators of a unit and what a deployment can use. It gives the kinds of
oracle message, the types, the definitions, the protocols, the relations and the schemes that the
text declares, or one place at which the text is refused. A text that breaks two rules is refused
for the one that the reading meets first, and that place need not be the first in the text: the uses
of a deployment are read before its carrier. The vocabulary of the text is what the units in its
lines with `use` declare, with the kinds of its lines with `kind`. `elaborate` reads a text at a
vocabulary that is given in the place of the units. A declaration speaks of the declarations that
stand before it. Two declarations have two names, and neither is the name of a declaration of a
unit.

The code of a definition and the description of a protocol declare what they mention, and what one
of these declarations mentions, and nothing else of the vocabulary of the text (`Def.least`,
`Description.least`). What the units of a text and its kinds declare passes the check of a
vocabulary (`vocabulary_of_elaborateWith`). A vocabulary that `elaborate` is given is checked with a
kind of the text, and not by itself: the part that a definition or a protocol declares is checked
with it.

**What an accepted text gives is checked** (`checked_of_elaborateWith`): the code of a definition
or of a relation has passed `Def.check` and the description of a protocol `Description.check`, and
where one is linked with everything that it calls, the whole passes `Resolved.checked` or
`ResolvedDescription.checked`. Each is its own `least`. A scheme holds the protocol and the relation
of the text that it names. The schemes are those that the text says, with each setting of a
deployment under its name (`said_of_elaborateWith`).
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- What a text says, in the order of the text: the units that it uses, and what it declares. -/
structure Module where
  name : Key
  uses : List UnitName
  /-- The kinds of oracle message that the text declares. -/
  kinds : List KindDecl
  /-- The vocabulary that the text is read at: what its units declare, and its kinds. -/
  vocabulary : Vocabulary
  types : List NamedType
  definitions : List Definition
  protocols : List ProtocolDefinition
  relations : List Relation
  schemes : List SchemeDefinition

/-- The declarations after one more. -/
def declare (environment : Environment) (item : Item) : Except Refusal Environment :=
  if environment.names.contains item.name.key then refuse item.name.position .used
  else match item with
  | .type item => do
    let made ← namedType environment item
    return { environment with types := environment.types ++ [made] }
  | .definition item => do
    let made ← define environment item
    return { environment with definitions := environment.definitions ++ [made] }
  | .protocol item => do
    let made ← performing environment item
    return { environment with protocols := environment.protocols ++ [made] }
  | .relation item => do
    let made ← relate environment item
    return { environment with relations := environment.relations ++ [made] }
  | .scheme item => do
    let made ← assemble environment item
    return { environment with schemes := environment.schemes ++ [made] }

/-- The declarations after a list of them. -/
def declareAll : Environment → List Item → Except Refusal Environment
  | environment, [] => .ok environment
  | environment, first :: rest => do declareAll (← declare environment first) rest

/-- What stands around the declarations of a tree: a vocabulary and the records of units, what the
units that the tree uses declare, and its kinds of oracle message. -/
def Environment.around (vocabulary : Vocabulary) (units : List UnitData)
    (records : List UnitRecord) (file : File) : Except Refusal Environment := do
  (← Environment.usingAll units { vocabulary, records } file.uses).withKinds file.kinds

/-- **The declarations of a tree**, at a vocabulary, with the units that it can use besides and the
records of units. -/
def Environment.ofFile (vocabulary : Vocabulary) (units : List UnitData)
    (records : List UnitRecord) (file : File) : Except Refusal Environment := do
  declareAll (← Environment.around vocabulary units records file) file.items

/-- What a tree says, at a vocabulary, with the units that it can use besides and the records of
units. -/
def elaborateFile (vocabulary : Vocabulary) (units : List UnitData) (records : List UnitRecord)
    (file : File) : Except Refusal Module := do
  let made ← Environment.ofFile vocabulary units records file
  return {
    name := file.name.key
    uses := made.units
    kinds := made.kinds
    vocabulary := made.vocabulary
    types := made.types
    definitions := made.definitions
    protocols := made.protocols
    relations := made.relations
    schemes := made.schemes }

/-- **What a text says**, beside the units that it can use and the records of units, or the place at
which the text is refused. -/
def elaborateWith (units : List UnitData) (text : List Nat) (records : List UnitRecord := []) :
    Except Refusal Module := do
  elaborateFile ⟨[], [], [], []⟩ units records (← parse text)

/-- What a text says at a vocabulary that is given. A text that says itself which units it uses is
refused. -/
def elaborate (vocabulary : Vocabulary) (text : List Nat) (records : List UnitRecord := []) :
    Except Refusal Module := do
  elaborateFile vocabulary [] records (← parse text)

/-! ## What an accepted text gives is checked -/

/-- Whether every definition, protocol, relation and scheme of the declarations is checked, in the
vocabulary around them, and each scheme is of the declarations that it names. -/
structure Environment.Checked (environment : Environment) : Prop where
  definitions : ∀ definition ∈ environment.definitions,
    definition.Checked environment.vocabulary
  protocols : ∀ protocol ∈ environment.protocols, protocol.Checked environment.vocabulary
  relations : ∀ relation ∈ environment.relations,
    relation.definition.Checked environment.vocabulary
  schemes : ∀ scheme ∈ environment.schemes,
    scheme.Checked environment.vocabulary environment.units environment.records
  named : ∀ scheme ∈ environment.schemes,
    scheme.Of environment.protocols environment.relations

theorem checked_of_checkedDefinition {environment : Environment} {head : Head} {code : Def}
    {calls : List Key} {made : Definition} (before : environment.Checked)
    (accepted : checkedDefinition environment head code calls = .ok made) :
    made.Checked environment.vocabulary := by
  unfold checkedDefinition at accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  next passes =>
    cases linking : environment.link head.name.position code.least calls with
    | error => rw [linking] at accepted; nomatch accepted
    | ok linked =>
      rw [linking] at accepted
      cases accepted
      have whole := Environment.inHand_of_link passes code.least_least before.definitions linking
      exact {
        code := fun other same => by cases same; exact passes
        least := fun other same => by cases same; exact code.least_least
        source := fun other same => by rw [(whole other same).1]
        linked := fun other same => (whole other same).2 }

theorem checked_of_defineBody {environment : Environment} {head : Head} {signature : Signature}
    {listed : List Name} {start : State} {body : Elab Nat} {made : Definition}
    (before : environment.Checked)
    (accepted : defineBody environment head signature listed start body = .ok made) :
    made.Checked environment.vocabulary := by
  obtain ⟨⟨level, state⟩, -, accepted⟩ := of_bind accepted
  obtain ⟨left, -, accepted⟩ := of_bind accepted
  obtain ⟨same, -, accepted⟩ := of_bind accepted
  split at accepted
  · exact checked_of_checkedDefinition before accepted
  · nomatch accepted

theorem checked_of_define {environment : Environment} {item : DefItem} {made : Definition}
    (before : environment.Checked) (accepted : define environment item = .ok made) :
    made.Checked environment.vocabulary := by
  obtain ⟨scope, -, accepted⟩ := of_bind accepted
  obtain ⟨parameters, -, accepted⟩ := of_bind accepted
  obtain ⟨result, -, accepted⟩ := of_bind accepted
  obtain ⟨keys, -, accepted⟩ := of_bind accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
    exact ⟨fun _ same => (nomatch same), fun _ same => (nomatch same),
      fun _ same => (nomatch same), fun _ same => (nomatch same)⟩
  · exact checked_of_defineBody before accepted

theorem checked_of_checkedProtocol {environment : Environment} {item : ProtocolItem}
    {body : Performed} {made : ProtocolDefinition} (before : environment.Checked)
    (accepted : checkedProtocol environment item body = .ok made) :
    made.Checked environment.vocabulary := by
  unfold checkedProtocol at accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  · nomatch accepted
  next passes written =>
    have inPlace := check_of_passes written
    cases linking : environment.linkProtocol item.name.position body.code.least
        (body.slots.map Called.least) body.calls with
    | error => rw [linking] at accepted; nomatch accepted
    | ok linked =>
      rw [linking] at accepted
      cases accepted
      have whole := Environment.checked_of_linkProtocol passes body.code.least_least inPlace
        before.definitions before.protocols linking
      exact {
        code := passes
        least := body.code.least_least
        made := inPlace
        source := fun other same => (whole other same).1
        linked := fun other same => (whole other same).2 }

theorem checked_of_performing {environment : Environment} {item : ProtocolItem}
    {made : ProtocolDefinition} (before : environment.Checked)
    (accepted : performing environment item = .ok made) :
    made.Checked environment.vocabulary := by
  obtain ⟨scope, -, accepted⟩ := of_bind accepted
  obtain ⟨⟨body, state⟩, -, accepted⟩ := of_bind accepted
  exact checked_of_checkedProtocol before accepted

theorem checked_of_relate {environment : Environment} {item : RelationItem} {made : Relation}
    (before : environment.Checked) (accepted : relate environment item = .ok made) :
    made.definition.Checked environment.vocabulary := by
  unfold relate at accepted
  dsimp only at accepted
  split at accepted
  case h_2 => nomatch accepted
  split at accepted
  case h_2 => nomatch accepted
  obtain ⟨scope, -, accepted⟩ := of_bind accepted
  split at accepted
  · nomatch accepted
  split at accepted
  case h_2 => nomatch accepted
  obtain ⟨definition, given, accepted⟩ := of_bind accepted
  split at accepted
  · cases accepted
    exact checked_of_defineBody before given
  · nomatch accepted

theorem checked_of_assemble {environment : Environment} {item : SchemeItem}
    {made : SchemeDefinition} (before : environment.Checked)
    (accepted : assemble environment item = .ok made) :
    made.Checked environment.vocabulary environment.units environment.records ∧
      made.Of environment.protocols environment.relations := by
  obtain ⟨-, named, checked⟩ := of_assemble accepted
  obtain ⟨protocol, there, -, -, stage, whole, stages⟩ := named.protocol
  obtain ⟨relation, here, -, -, linked⟩ := named.relation
  refine ⟨checked ?_ ((before.relations relation here).linked _ linked), named⟩
  rw [stages]
  exact List.forall_mem_singleton.mpr ((before.protocols protocol there).linked stage whole)

theorem of_mem_append {α : Type} {holds : α → Prop} {entries : List α} {last : α}
    (before : ∀ entry ∈ entries, holds entry) (here : holds last) :
    ∀ entry ∈ entries ++ [last], holds entry := by
  intro entry member
  rcases List.mem_append.mp member with old | new
  · exact before entry old
  · cases List.mem_singleton.mp new
    exact here

/-- Whether the same stands around the declarations of two environments. -/
structure Environment.SameAround (one other : Environment) : Prop where
  vocabulary : one.vocabulary = other.vocabulary
  units : one.units = other.units
  kinds : one.kinds = other.kinds
  records : one.records = other.records

/-- One more declaration keeps everything checked, and what stands around the declarations. -/
theorem checked_of_declare {environment made : Environment} {item : Item}
    (accepted : declare environment item = .ok made) (before : environment.Checked) :
    made.Checked ∧ made.SameAround environment := by
  unfold declare at accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · obtain ⟨type, -, accepted⟩ := of_bind accepted
    cases accepted
    exact ⟨⟨before.definitions, before.protocols, before.relations, before.schemes, before.named⟩,
      rfl, rfl, rfl, rfl⟩
  · obtain ⟨definition, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_define before given
    exact ⟨⟨of_mem_append before.definitions here, before.protocols, before.relations,
      before.schemes, before.named⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨protocol, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_performing before given
    exact ⟨⟨before.definitions, of_mem_append before.protocols here, before.relations,
      before.schemes, fun scheme there =>
        (before.named scheme there).mono (List.subset_append_left _ _) (List.Subset.refl _)⟩,
      rfl, rfl, rfl, rfl⟩
  · obtain ⟨relation, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_relate before given
    exact ⟨⟨before.definitions, before.protocols, of_mem_append before.relations here,
      before.schemes, fun scheme there =>
        (before.named scheme there).mono (List.Subset.refl _) (List.subset_append_left _ _)⟩,
      rfl, rfl, rfl, rfl⟩
  · obtain ⟨scheme, given, accepted⟩ := of_bind accepted
    cases accepted
    obtain ⟨here, named⟩ := checked_of_assemble before given
    exact ⟨⟨before.definitions, before.protocols, before.relations,
      of_mem_append before.schemes here, of_mem_append before.named named⟩, rfl, rfl, rfl, rfl⟩

theorem checked_of_declareAll : ∀ {items : List Item} {environment made : Environment},
    declareAll environment items = .ok made → environment.Checked →
      made.Checked ∧ made.SameAround environment
  | [], _, _, accepted, before => by cases accepted; exact ⟨before, rfl, rfl, rfl, rfl⟩
  | _ :: _, _, _, accepted, before => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    obtain ⟨checked, one⟩ := checked_of_declare first before
    obtain ⟨last, others⟩ := checked_of_declareAll accepted checked
    exact ⟨last, others.vocabulary.trans one.vocabulary, others.units.trans one.units,
      others.kinds.trans one.kinds, others.records.trans one.records⟩

theorem declareAll_append {item : Item} : ∀ {items : List Item} {environment : Environment},
    declareAll environment (items ++ [item]) = (declareAll environment items).bind (declare · item)
  | [], environment => by
    simp only [List.nil_append, declareAll, bind, Except.bind]
    cases declare environment item <;> rfl
  | first :: rest, environment => by
    simp only [List.cons_append, declareAll, bind, Except.bind]
    cases declare environment first with
    | error => rfl
    | ok next => exact declareAll_append

/-- **A tree with one more declaration after its last** says it over what the tree says. -/
theorem ofFile_append {vocabulary : Vocabulary} {units : List UnitData}
    {records : List UnitRecord} {file : File} {item : Item} :
    Environment.ofFile vocabulary units records { file with items := file.items ++ [item] } =
      (Environment.ofFile vocabulary units records file).bind (declare · item) := by
  unfold Environment.ofFile
  rw [show Environment.around vocabulary units records { file with items := file.items ++ [item] } =
    Environment.around vocabulary units records file from rfl]
  simp only [bind, Except.bind]
  cases Environment.around vocabulary units records file with
  | error => rfl
  | ok around => exact declareAll_append

/-- Whether nothing of a text is declared, and these are the records of units. -/
structure Environment.Undeclared (records : List UnitRecord) (environment : Environment) :
    Prop where
  definitions : environment.definitions = []
  protocols : environment.protocols = []
  relations : environment.relations = []
  schemes : environment.schemes = []
  records : environment.records = records

/-- One more unit in use declares nothing of the text. -/
theorem undeclared_of_using {units : List UnitData} {records : List UnitRecord}
    {environment made : Environment} {item : UseItem} (empty : environment.Undeclared records)
    (accepted : environment.using units item = .ok made) : made.Undeclared records := by
  obtain ⟨unit, -, accepted⟩ := of_bind accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  obtain ⟨operators, -, accepted⟩ := of_bind accepted
  obtain ⟨meanings, -, accepted⟩ := of_bind accepted
  cases accepted
  exact ⟨empty.definitions, empty.protocols, empty.relations, empty.schemes, empty.records⟩

/-- The units in use declare nothing of the text. -/
theorem undeclared_of_usingAll {units : List UnitData} {records : List UnitRecord} :
    ∀ {uses : List UseItem} {environment made : Environment},
    environment.Undeclared records → Environment.usingAll units environment uses = .ok made →
    made.Undeclared records
  | [], _, _, empty, accepted => by cases accepted; exact empty
  | _ :: _, _, _, empty, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    exact undeclared_of_usingAll (undeclared_of_using empty first) accepted

/-- Neither the units in use nor the kinds of oracle message are such declarations. -/
theorem undeclared_of_around {vocabulary : Vocabulary} {units : List UnitData}
    {records : List UnitRecord} {file : File} {around : Environment}
    (accepted : Environment.around vocabulary units records file = .ok around) :
    around.Undeclared records := by
  obtain ⟨before, used, accepted⟩ := of_bind accepted
  have empty := undeclared_of_usingAll (records := records) ⟨rfl, rfl, rfl, rfl, rfl⟩ used
  obtain ⟨own, kinds, -, -, -, rfl⟩ := of_withKinds accepted
  exact ⟨empty.definitions, empty.protocols, empty.relations, empty.schemes, empty.records⟩

/-- One more line with `use` adds its unit, by its name and at its version. -/
theorem units_of_using {units : List UnitData} {environment made : Environment} {item : UseItem}
    (accepted : environment.using units item = .ok made) :
    made.units = environment.units ++ [⟨item.name.key, item.version⟩] := by
  obtain ⟨unit, found, accepted⟩ := of_bind accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  obtain ⟨operators, -, accepted⟩ := of_bind accepted
  obtain ⟨meanings, -, accepted⟩ := of_bind accepted
  cases accepted
  rw [(find_of_givenUnder found).1]

/-- The units in use are those of the lines with `use`, in their order. -/
theorem units_of_usingAll {units : List UnitData} : ∀ {uses : List UseItem}
    {environment made : Environment}, Environment.usingAll units environment uses = .ok made →
    made.units = environment.units ++ uses.map fun item => ⟨item.name.key, item.version⟩
  | [], _, _, accepted => by cases accepted; rw [List.map_nil, List.append_nil]
  | _ :: _, _, _, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    rw [units_of_usingAll accepted, units_of_using first, List.append_assoc, List.map_cons,
      List.singleton_append]

/-- Whether everything that a text gives is checked, in the vocabulary of the text and at the
records of the units that a deployment can use. -/
structure Module.Checked (records : List UnitRecord) (made : Module) : Prop where
  definitions : ∀ definition ∈ made.definitions, definition.Checked made.vocabulary
  protocols : ∀ protocol ∈ made.protocols, protocol.Checked made.vocabulary
  relations : ∀ relation ∈ made.relations, relation.definition.Checked made.vocabulary
  schemes : ∀ scheme ∈ made.schemes, scheme.Checked made.vocabulary made.uses records
  named : ∀ scheme ∈ made.schemes, scheme.Of made.protocols made.relations

/-- An environment with no declaration of a text is checked. -/
theorem Environment.Undeclared.checked {records : List UnitRecord} {environment : Environment}
    (empty : environment.Undeclared records) : environment.Checked :=
  ⟨by simp [empty.definitions], by simp [empty.protocols], by simp [empty.relations],
    by simp [empty.schemes], by simp [empty.schemes]⟩

/-- The declarations of a tree are checked, and what its lines with `use` and with `kind` give
stands around them. -/
theorem checked_of_ofFile {vocabulary : Vocabulary} {units : List UnitData}
    {records : List UnitRecord} {file : File} {made : Environment}
    (accepted : Environment.ofFile vocabulary units records file = .ok made) :
    made.Checked ∧ made.records = records ∧
      ∃ around, Environment.around vocabulary units records file = .ok around ∧
        made.SameAround around := by
  obtain ⟨around, before, declared⟩ := of_bind accepted
  have empty := undeclared_of_around before
  obtain ⟨checked, same⟩ := checked_of_declareAll declared empty.checked
  exact ⟨checked, same.records.trans empty.records, around, before, same⟩

/-- What a tree gives is checked, in the vocabulary that it is read at. -/
theorem checked_of_elaborateFile {vocabulary : Vocabulary} {units : List UnitData}
    {records : List UnitRecord} {file : File} {made : Module}
    (accepted : elaborateFile vocabulary units records file = .ok made) :
    made.Checked records := by
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨checked, same, -⟩ := checked_of_ofFile declared
  exact {
    definitions := checked.definitions
    protocols := checked.protocols
    relations := checked.relations
    schemes := same ▸ checked.schemes
    named := checked.named }

/-- **What an accepted text gives is checked** (`Definition.Checked`,
`ProtocolDefinition.Checked`, `SchemeDefinition.Checked`), in the vocabulary of the text, which is
what its units declare and its kinds:

- the code of a definition or a relation whose body the text gives has passed `Def.check`;
- the description of a protocol has passed `Description.check`, and the code of each check and
  choice that the protocol writes in place `Def.check`;
- where the text gives the code of everything that a definition, a relation or a protocol calls,
  `linked` is that code or description with what it calls, and it passes `Resolved.checked` or
  `ResolvedDescription.checked` in the vocabulary of the text;
- each of these declares what it mentions and nothing else: it is its own `least`;
- a scheme holds such a description and such code, those of the protocol and of the relation that it
  names (`SchemeDefinition.Of`). Its deployment has the keys of its uses in order, has each unit in
  the part that its record says, and gives it as many numbers as the record names and an
  implementation of each function that the unit leaves open, or of none; a commitment has the key of
  a kind of oracle message that the protocol of the scheme declares. A unit of the deployment whose
  name is that of a unit in use has the version of that one. The units in use are those of the lines
  with `use`
  (`uses_of_elaborateWith`). No two goals are of one property. A bound is over the static naturals,
  the numbers of the scheme and the classes of queries that the deployment counts (`Bound`). Each of
  these numbers is of a type of which a coin can be drawn, or an argument that a use of the
  deployment has (`Given`), and none is listed twice.

It says nothing of a definition that is `= given` but that nothing is linked with it, nothing of
the meaning of the code, and not that the code says what the text says. -/
theorem checked_of_elaborateWith {units : List UnitData} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) : made.Checked records := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  exact checked_of_elaborateFile accepted

/-- **The units that an accepted text uses are those of its lines with `use`**, in their order, each
by its name and at its version. -/
theorem uses_of_elaborateWith {units : List UnitData} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) :
    ∃ file, parse text = .ok file ∧
      made.uses = file.uses.map fun item => ⟨item.name.key, item.version⟩ := by
  obtain ⟨file, tree, accepted⟩ := of_bind accepted
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨-, -, around, before, same⟩ := checked_of_ofFile declared
  obtain ⟨after, used, before⟩ := of_bind before
  obtain ⟨own, kinds, -, -, -, rfl⟩ := of_withKinds before
  exact ⟨file, tree, same.units.trans (units_of_usingAll used)⟩

/-! ## The schemes are those that the text says -/

/-- One more declaration adds the scheme that it says, where it is of one, and no other. -/
theorem said_of_declare {environment made : Environment} {item : Item}
    (accepted : declare environment item = .ok made) :
    (∀ scheme ∈ made.schemes, scheme ∈ environment.schemes ∨
      ∃ said, item = .scheme said ∧ said.Says environment.records scheme) ∧
    (∀ scheme ∈ environment.schemes, scheme ∈ made.schemes) ∧
    ∀ said, item = .scheme said →
      ∃ scheme ∈ made.schemes, said.Says environment.records scheme := by
  unfold declare at accepted
  split at accepted
  · nomatch accepted
  split at accepted
  case h_5 item _ =>
    obtain ⟨scheme, given, accepted⟩ := of_bind accepted
    cases accepted
    have says := (of_assemble given).1
    refine ⟨fun other member => ?_, fun _ member => List.mem_append_left _ member,
      fun said same => ⟨scheme, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩⟩
    · rcases List.mem_append.mp member with old | new
      · exact .inl old
      · cases List.mem_singleton.mp new
        exact .inr ⟨item, rfl, says⟩
    · cases same
      exact says
  all_goals
    obtain ⟨_, -, accepted⟩ := of_bind accepted
    cases accepted
    exact ⟨fun _ member => .inl member, fun _ member => member, fun _ same => nomatch same⟩

theorem said_of_declareAll : ∀ {items : List Item} {environment made : Environment},
    declareAll environment items = .ok made → environment.Checked →
      (∀ scheme ∈ made.schemes, scheme ∈ environment.schemes ∨
        ∃ item, .scheme item ∈ items ∧ item.Says environment.records scheme) ∧
      (∀ scheme ∈ environment.schemes, scheme ∈ made.schemes) ∧
      ∀ item, .scheme item ∈ items → ∃ scheme ∈ made.schemes, item.Says environment.records scheme
  | [], _, _, accepted, _ => by
    cases accepted
    exact ⟨fun _ member => .inl member, fun _ member => member,
      fun _ none => (List.not_mem_nil none).elim⟩
  | first :: _, _, _, accepted, before => by
    obtain ⟨next, here, accepted⟩ := of_bind accepted
    obtain ⟨checked, same⟩ := checked_of_declare here before
    obtain ⟨old, kept, new⟩ := said_of_declare here
    obtain ⟨older, keeps, newer⟩ := said_of_declareAll accepted checked
    rw [same.records] at older newer
    refine ⟨fun scheme member => ?_, fun scheme member => keeps scheme (kept scheme member),
      fun item member => ?_⟩
    · rcases older scheme member with there | ⟨item, there, says⟩
      · exact (old scheme there).imp_right fun ⟨item, same, says⟩ =>
          ⟨item, same ▸ List.mem_cons_self, says⟩
      · exact .inr ⟨item, List.mem_cons_of_mem _ there, says⟩
    · rcases List.mem_cons.mp member with same | there
      · obtain ⟨scheme, inside, says⟩ := new item same.symm
        exact ⟨scheme, keeps scheme inside, says⟩
      · exact newer item there

/-- The schemes that a file gives are those that its declarations say. -/
theorem said_of_elaborateFile {vocabulary : Vocabulary} {units : List UnitData}
    {records : List UnitRecord} {file : File} {made : Module}
    (accepted : elaborateFile vocabulary units records file = .ok made) :
    (∀ scheme ∈ made.schemes, ∃ item, .scheme item ∈ file.items ∧ item.Says records scheme) ∧
      ∀ item, .scheme item ∈ file.items → ∃ scheme ∈ made.schemes, item.Says records scheme := by
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨around, before, declared⟩ := of_bind declared
  have empty := undeclared_of_around before
  obtain ⟨old, -, new⟩ := said_of_declareAll declared empty.checked
  rw [empty.records] at old new
  refine ⟨fun scheme member => (old scheme member).resolve_left ?_, new⟩
  rw [empty.schemes]
  exact List.not_mem_nil

/-- **The schemes of an accepted text are those that it says** (`SchemeItem.Says`): each is of a
declaration of the text, and each declaration of a scheme gives one. So a use stands in a deployment
where a line of the text says it, with each number and each implementation under the name that the
record of the unit has for it, and no line is left out. Of the goals it says which properties they
are of, and in which order, and nothing of their errors. The errors are compared in the tests of the
schemes' texts. -/
theorem said_of_elaborateWith {units : List UnitData} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) :
    ∃ file, parse text = .ok file ∧
      (∀ scheme ∈ made.schemes, ∃ item, .scheme item ∈ file.items ∧ item.Says records scheme) ∧
      ∀ item, .scheme item ∈ file.items → ∃ scheme ∈ made.schemes, item.Says records scheme := by
  obtain ⟨file, tree, accepted⟩ := of_bind accepted
  exact ⟨file, tree, said_of_elaborateFile accepted⟩

/-! ## The kinds and the vocabulary are those that the text says -/

/-- The units in use declare nothing of the text, no kind of oracle message either. -/
theorem kinds_of_usingAll {units : List UnitData} : ∀ {uses : List UseItem}
    {environment made : Environment}, Environment.usingAll units environment uses = .ok made →
      made.kinds = environment.kinds
  | [], _, _, accepted => by cases accepted; rfl
  | _ :: _, _, _, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    rw [kinds_of_usingAll accepted]
    obtain ⟨unit, -, first⟩ := of_bind first
    split at first
    · nomatch first
    split at first
    · nomatch first
    split at first
    · nomatch first
    split at first
    · nomatch first
    obtain ⟨operators, -, first⟩ := of_bind first
    obtain ⟨meanings, -, first⟩ := of_bind first
    cases first
    rfl

/-- **The kinds that an accepted text declares are those of its lines with `kind`**: there are as
many, and each is what the line in its place says (`KindItem.Says`). The vocabulary of the text has
each under its name. Nothing is said of the static arguments that the line gives the reader. The
types of a message, of a question and of an answer are compared with those of the reader by the
check of the vocabulary (`vocabulary_of_elaborateWith`). -/
theorem kinds_of_elaborateWith {units : List UnitData} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) :
    ∃ file, parse text = .ok file ∧ made.kinds.length = file.kinds.length ∧
      (∀ entry ∈ file.kinds.zip made.kinds, entry.1.Says entry.2) ∧
      ∀ kind ∈ made.kinds, made.vocabulary.kind? kind.key = some kind := by
  obtain ⟨file, tree, accepted⟩ := of_bind accepted
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨-, -, around, before, same⟩ := checked_of_ofFile declared
  obtain ⟨after, used, before⟩ := of_bind before
  obtain ⟨own, kinds, many, says, all, rfl⟩ := of_withKinds before
  have none : after.kinds = [] := kinds_of_usingAll used
  have ordered : increasing (after.vocabulary.kinds.map (·.key)) = true :=
    holds_of_firstRefused _ (sound_of_usingAll (sound_of_none rfl rfl) used).vocabulary
      (increasing (after.vocabulary.kinds.map (·.key)), .order "kinds")
      (by simp [Vocabulary.formRules])
  obtain ⟨inOrder, members⟩ := together_spec ordered all
  have lines : environment.kinds = own := by rw [same.kinds, none, List.nil_append]
  refine ⟨file, tree, lines ▸ many, lines ▸ says, fun kind member => ?_⟩
  rw [lines] at member
  rw [same.vocabulary]
  exact find?_of_increasing (fun _ _ same => same) inOrder kind ((members kind).mpr (.inr member))

/-- **The vocabulary of an accepted text passes the check**, whatever the text declares. -/
theorem vocabulary_of_elaborateWith {units : List UnitData} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) : made.vocabulary.check = .ok () := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨-, -, around, before, same⟩ := checked_of_ofFile declared
  obtain ⟨after, used, before⟩ := of_bind before
  exact same.vocabulary ▸
    (sound_of_withKinds (sound_of_usingAll (sound_of_none rfl rfl) used) before).vocabulary

/-- **The vocabulary of a text that is read at a given one** is the given one with the kinds that
the text declares. -/
theorem vocabulary_of_elaborate {vocabulary : Vocabulary} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborate vocabulary text records = .ok made) :
    ∃ kinds, together (·.key) vocabulary.kinds made.kinds = .ok kinds ∧
      made.vocabulary = { vocabulary with kinds } := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨-, -, around, before, same⟩ := checked_of_ofFile declared
  obtain ⟨after, used, before⟩ := of_bind before
  obtain ⟨own, kinds, -, -, all, rfl⟩ := of_withKinds before
  cases uses : file.uses with
  | nil =>
    rw [uses] at used
    cases used
    exact ⟨kinds, by rw [same.kinds]; exact all, same.vocabulary⟩
  | cons first rest => rw [uses] at used; nomatch used

/-- It is the given one where the text declares no kind. -/
theorem vocabulary_of_elaborate_of_none {vocabulary : Vocabulary} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborate vocabulary text records = .ok made) (none : made.kinds = []) :
    made.vocabulary = vocabulary := by
  obtain ⟨kinds, all, same⟩ := vocabulary_of_elaborate accepted
  rw [none] at all
  cases all
  exact same

/-- `checked_of_elaborateWith` of a text that is read at a given vocabulary. -/
theorem checked_of_elaborate {vocabulary : Vocabulary} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborate vocabulary text records = .ok made) : made.Checked records := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  exact checked_of_elaborateFile accepted

/-- `said_of_elaborateWith` of a text that is read at a given vocabulary. -/
theorem said_of_elaborate {vocabulary : Vocabulary} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborate vocabulary text records = .ok made) :
    ∃ file, parse text = .ok file ∧
      (∀ scheme ∈ made.schemes, ∃ item, .scheme item ∈ file.items ∧ item.Says records scheme) ∧
      ∀ item, .scheme item ∈ file.items → ∃ scheme ∈ made.schemes, item.Says records scheme := by
  obtain ⟨file, tree, accepted⟩ := of_bind accepted
  exact ⟨file, tree, said_of_elaborateFile accepted⟩

end

end Quod.Frontend
