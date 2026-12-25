module

public import Quod.Frontend.Code
public import Quod.Frontend.Parse
public import Quod.Frontend.Relation
public import Quod.Frontend.Scheme
public import Quod.Frontend.Unit

/-!
# From a text to its declarations

`elaborateWith` reads a text beside the units that a text can use, and gives the types, the
definitions, the protocols and the relations that the text declares, or the first place at which
the text is refused. The vocabulary of the text is what the units in its lines with `use` declare.
`elaborate` reads a text at a vocabulary that is given, and beside no unit. A declaration speaks of
the declarations that stand before it. Two declarations have two names, and neither is the name of
a declaration of a unit.

The code of a definition and the description of a protocol hold the whole vocabulary of the text.
What the units of a text declare passes the check of a vocabulary (`vocabulary_of_elaborateWith`). A
vocabulary that `elaborate` is given is checked with the code of each definition and protocol, and
not by itself.

**What an accepted text gives is checked** (`checked_of_elaborateWith`): the code of a definition
or of a relation has passed `Def.check` and the description of a protocol `Description.check`, and
where one is linked with everything that it calls, the whole passes `Resolved.checked` or
`ResolvedDescription.checked`, which is what the store asks of what it links.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- What a text says, in the order of the text: the units that it uses, and what it declares. -/
structure Module where
  name : Key
  uses : List UnitName
  /-- The vocabulary that the text is read at. -/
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

/-- What a tree says, at a vocabulary, with the units that it can use besides and the records of
those that a deployment can use. -/
def elaborateFile (vocabulary : Vocabulary) (units : List TextUnit) (records : List UnitRecord)
    (file : File) : Except Refusal Module := do
  let around ← Environment.usingAll units { vocabulary, records } file.uses
  let made ← declareAll around file.items
  return {
    name := file.name.key
    uses := file.uses.map fun item => ⟨item.name.key, item.version⟩
    vocabulary := around.vocabulary
    types := made.types
    definitions := made.definitions
    protocols := made.protocols
    relations := made.relations
    schemes := made.schemes }

/-- **What a text says**, beside the units that it can use and the records of those that a
deployment can use, or the place at which the text is refused. -/
def elaborateWith (units : List TextUnit) (text : List Nat) (records : List UnitRecord := []) :
    Except Refusal Module := do
  elaborateFile ⟨[], [], [], []⟩ units records (← parse text)

/-- What a text says at a vocabulary that is given. A text that says itself which units it uses is
refused. -/
def elaborate (vocabulary : Vocabulary) (text : List Nat) (records : List UnitRecord := []) :
    Except Refusal Module := do
  elaborateFile vocabulary [] records (← parse text)

/-! ## What an accepted text gives is checked -/

/-- Whether every definition, protocol and relation of the declarations is checked, in the
vocabulary around them. -/
structure Environment.Checked (environment : Environment) : Prop where
  definitions : ∀ definition ∈ environment.definitions,
    definition.Checked environment.vocabulary
  protocols : ∀ protocol ∈ environment.protocols, protocol.Checked environment.vocabulary
  relations : ∀ relation ∈ environment.relations,
    relation.definition.Checked environment.vocabulary
  schemes : ∀ scheme ∈ environment.schemes,
    scheme.Checked environment.vocabulary environment.records

theorem checked_of_checkedDefinition {environment : Environment} {head : Head} {code : Def}
    {calls : List Key} {made : Definition} (before : environment.Checked)
    (accepted : checkedDefinition environment head code calls = .ok made) :
    made.Checked environment.vocabulary := by
  unfold checkedDefinition at accepted
  split at accepted
  · nomatch accepted
  next passes =>
    cases linking : environment.link head.name.position code calls with
    | error => rw [linking] at accepted; nomatch accepted
    | ok linked =>
      rw [linking] at accepted
      cases accepted
      have whole := Environment.inHand_of_link passes before.definitions linking
      exact {
        code := fun other same => by cases same; exact passes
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
      fun _ same => (nomatch same)⟩
  · exact checked_of_defineBody before accepted

theorem checked_of_checkedProtocol {environment : Environment} {item : ProtocolItem}
    {body : Performed} {made : ProtocolDefinition} (before : environment.Checked)
    (accepted : checkedProtocol environment item body = .ok made) :
    made.Checked environment.vocabulary := by
  unfold checkedProtocol at accepted
  split at accepted
  · nomatch accepted
  · nomatch accepted
  next passes written =>
    have inPlace := check_of_passes written
    cases linking : environment.linkProtocol item.name.position body.code body.slots body.calls with
    | error => rw [linking] at accepted; nomatch accepted
    | ok linked =>
      rw [linking] at accepted
      cases accepted
      have whole := Environment.checked_of_linkProtocol passes inPlace before.definitions
        before.protocols linking
      exact {
        code := passes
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
    made.Checked environment.vocabulary environment.records := by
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
        split at accepted
        case h_2 => nomatch accepted
        next related linked =>
          obtain ⟨⟨deployment, classes⟩, read, accepted⟩ := of_bind accepted
          obtain ⟨goals, -, accepted⟩ := of_bind accepted
          cases accepted
          obtain ⟨ordered, uses⟩ := fitting_of_readDeployment read
          have stageOf := before.protocols protocol (List.mem_of_find?_eq_some found)
          have relationOf := before.relations relation (List.mem_of_find?_eq_some there)
          exact {
            stages := List.forall_mem_singleton.mpr (stageOf.linked stage whole)
            relation := relationOf.linked related linked
            ordered
            uses }

theorem of_mem_append {α : Type} {holds : α → Prop} {entries : List α} {last : α}
    (before : ∀ entry ∈ entries, holds entry) (here : holds last) :
    ∀ entry ∈ entries ++ [last], holds entry := by
  intro entry member
  rcases List.mem_append.mp member with old | new
  · exact before entry old
  · cases List.mem_singleton.mp new
    exact here

/-- One more declaration keeps everything checked, and the vocabulary and the records as they
are. -/
theorem checked_of_declare {environment made : Environment} {item : Item}
    (accepted : declare environment item = .ok made) (before : environment.Checked) :
    made.Checked ∧ made.vocabulary = environment.vocabulary ∧
      made.records = environment.records := by
  unfold declare at accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · obtain ⟨type, -, accepted⟩ := of_bind accepted
    cases accepted
    exact ⟨⟨before.definitions, before.protocols, before.relations, before.schemes⟩, rfl, rfl⟩
  · obtain ⟨definition, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_define before given
    exact ⟨⟨of_mem_append before.definitions here, before.protocols, before.relations,
      before.schemes⟩, rfl, rfl⟩
  · obtain ⟨protocol, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_performing before given
    exact ⟨⟨before.definitions, of_mem_append before.protocols here, before.relations,
      before.schemes⟩, rfl, rfl⟩
  · obtain ⟨relation, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_relate before given
    exact ⟨⟨before.definitions, before.protocols, of_mem_append before.relations here,
      before.schemes⟩, rfl, rfl⟩
  · obtain ⟨scheme, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_assemble before given
    exact ⟨⟨before.definitions, before.protocols, before.relations,
      of_mem_append before.schemes here⟩, rfl, rfl⟩

theorem checked_of_declareAll : ∀ {items : List Item} {environment made : Environment},
    declareAll environment items = .ok made → environment.Checked →
      made.Checked ∧ made.vocabulary = environment.vocabulary ∧
        made.records = environment.records
  | [], _, _, accepted, before => by cases accepted; exact ⟨before, rfl, rfl⟩
  | _ :: _, _, _, accepted, before => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    obtain ⟨checked, vocabulary, records⟩ := checked_of_declare first before
    obtain ⟨last, others, same⟩ := checked_of_declareAll accepted checked
    exact ⟨last, others.trans vocabulary, same.trans records⟩

/-- Whether nothing of a text is declared, and these are the records of units. -/
structure Environment.Undeclared (records : List UnitRecord) (environment : Environment) :
    Prop where
  definitions : environment.definitions = []
  protocols : environment.protocols = []
  relations : environment.relations = []
  schemes : environment.schemes = []
  records : environment.records = records

/-- One more unit in use declares nothing of the text. -/
theorem undeclared_of_using {units : List TextUnit} {records : List UnitRecord}
    {environment made : Environment} {item : UseItem} (empty : environment.Undeclared records)
    (accepted : environment.using units item = .ok made) : made.Undeclared records := by
  obtain ⟨unit, -, accepted⟩ := of_bind accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  split at accepted
  case isFalse => nomatch accepted
  split at accepted
  · nomatch accepted
  obtain ⟨meanings, -, accepted⟩ := of_bind accepted
  cases accepted
  exact ⟨empty.definitions, empty.protocols, empty.relations, empty.schemes, empty.records⟩

/-- The units in use declare nothing of the text. -/
theorem undeclared_of_usingAll {units : List TextUnit} {records : List UnitRecord} :
    ∀ {uses : List UseItem} {environment made : Environment},
    environment.Undeclared records → Environment.usingAll units environment uses = .ok made →
    made.Undeclared records
  | [], _, _, empty, accepted => by cases accepted; exact empty
  | _ :: _, _, _, empty, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    exact undeclared_of_usingAll (undeclared_of_using empty first) accepted

/-- Whether everything that a text gives is checked, in the vocabulary of the text and at the
records of the units that a deployment can use. -/
structure Module.Checked (records : List UnitRecord) (made : Module) : Prop where
  definitions : ∀ definition ∈ made.definitions, definition.Checked made.vocabulary
  protocols : ∀ protocol ∈ made.protocols, protocol.Checked made.vocabulary
  relations : ∀ relation ∈ made.relations, relation.definition.Checked made.vocabulary
  schemes : ∀ scheme ∈ made.schemes, scheme.Checked made.vocabulary records

/-- What a tree gives is checked, in the vocabulary that it is read at. -/
theorem checked_of_elaborateFile {vocabulary : Vocabulary} {units : List TextUnit}
    {records : List UnitRecord} {file : File} {made : Module}
    (accepted : elaborateFile vocabulary units records file = .ok made) :
    made.Checked records := by
  obtain ⟨around, used, accepted⟩ := of_bind accepted
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  have empty := undeclared_of_usingAll (records := records) ⟨rfl, rfl, rfl, rfl, rfl⟩ used
  obtain ⟨checked, vocabulary, same⟩ := checked_of_declareAll declared
    ⟨by simp [empty.definitions], by simp [empty.protocols], by simp [empty.relations],
      by simp [empty.schemes]⟩
  have schemes := checked.schemes
  rw [same, empty.records] at schemes
  exact {
    definitions := vocabulary ▸ checked.definitions
    protocols := vocabulary ▸ checked.protocols
    relations := vocabulary ▸ checked.relations
    schemes := vocabulary ▸ schemes }

/-- **What an accepted text gives is checked** (`Definition.Checked`,
`ProtocolDefinition.Checked`, `SchemeDefinition.Checked`), in the vocabulary of the units that the
text uses:

- the code of a definition or a relation whose body the text gives has passed `Def.check`;
- the description of a protocol has passed `Description.check`, and the code of each check and
  choice that the protocol writes in place `Def.check`;
- where the text gives the code of everything that a definition, a relation or a protocol calls,
  `linked` is that code or description with what it calls, and it passes `Resolved.checked` or
  `ResolvedDescription.checked` in the vocabulary of the text;
- a scheme holds such a description and such code, and its deployment has the keys of its uses in
  order, has each unit in the part that its record says, and gives it what the record asks, but that
  an implementation may be missing; a commitment has the key of a kind of the vocabulary.

It says nothing of a definition that is `= given` but that nothing is linked with it, nothing of
the meaning of the code, and not that the code says what the text says. -/
theorem checked_of_elaborateWith {units : List TextUnit} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) : made.Checked records := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  exact checked_of_elaborateFile accepted

/-- **The vocabulary of an accepted text passes the check**, whatever the text declares. -/
theorem vocabulary_of_elaborateWith {units : List TextUnit} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborateWith units text records = .ok made) : made.vocabulary.check = .ok () := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  obtain ⟨around, used, accepted⟩ := of_bind accepted
  obtain ⟨environment, -, accepted⟩ := of_bind accepted
  cases accepted
  exact (sound_of_usingAll ⟨rfl, fun _ none => (List.not_mem_nil none).elim⟩ used).vocabulary

/-- The vocabulary of a text that is read at a given one is the given one. -/
theorem vocabulary_of_elaborate {vocabulary : Vocabulary} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborate vocabulary text records = .ok made) : made.vocabulary = vocabulary := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  obtain ⟨around, used, accepted⟩ := of_bind accepted
  obtain ⟨environment, -, accepted⟩ := of_bind accepted
  cases accepted
  cases uses : file.uses with
  | nil => rw [uses] at used; cases used; rfl
  | cons first rest => rw [uses] at used; nomatch used

/-- `checked_of_elaborateWith` of a text that is read at a given vocabulary. -/
theorem checked_of_elaborate {vocabulary : Vocabulary} {text : List Nat}
    {records : List UnitRecord} {made : Module}
    (accepted : elaborate vocabulary text records = .ok made) : made.Checked records := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  exact checked_of_elaborateFile accepted

end

end Quod.Frontend
