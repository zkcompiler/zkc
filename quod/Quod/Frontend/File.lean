module

public import Quod.Frontend.Code
public import Quod.Frontend.Parse

/-!
# From a text to its declarations

`elaborate` reads a text at a vocabulary, which holds what the units in use declare, and gives the
types and the definitions that the text declares, or the first place at which the text is refused.
A declaration speaks of the declarations that stand before it. Two declarations have two names,
and neither is the name of a declaration of a unit.

The code of a definition holds the whole vocabulary that the text is read at.

**What an accepted text gives is checked** (`checked_of_elaborate`): the code of a definition has
passed `Def.check`, and where it is linked with everything that it calls, the whole passes
`Resolved.checked`, which is what the store asks of a definition that it links.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- What a text declares, in the order of the text. -/
structure Module where
  name : Key
  types : List NamedType
  definitions : List Definition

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
  | .protocol item => refuse item.position .noProtocols

/-- The declarations after a list of them. -/
def declareAll : Environment → List Item → Except Refusal Environment
  | environment, [] => .ok environment
  | environment, first :: rest => do declareAll (← declare environment first) rest

/-- What a tree declares, at a vocabulary. -/
def elaborateFile (vocabulary : Vocabulary) (file : File) : Except Refusal Module := do
  let made ← declareAll ⟨vocabulary, [], []⟩ file.items
  return ⟨file.name.key, made.types, made.definitions⟩

/-- **What a text declares**, at a vocabulary, or the place at which the text is refused. -/
def elaborate (vocabulary : Vocabulary) (text : List Nat) : Except Refusal Module := do
  elaborateFile vocabulary (← parse text)

/-! ## What an accepted text gives is checked -/

/-- What a computation has done where it was not refused. -/
theorem of_bind {α β : Type} {first : Except Refusal α} {next : α → Except Refusal β} {result : β}
    (accepted : first.bind next = .ok result) :
    ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first with
  | error => nomatch accepted
  | ok value => exact ⟨value, rfl, accepted⟩

/-- Whether every definition of the declarations is checked, in the vocabulary around them. -/
structure Environment.Checked (environment : Environment) : Prop where
  definitions : ∀ definition ∈ environment.definitions,
    definition.Checked environment.vocabulary

theorem checked_of_checkedDefinition {environment : Environment} {item : DefItem} {code : Def}
    {calls : List Key} {made : Definition} (before : environment.Checked)
    (accepted : checkedDefinition environment item code calls = .ok made) :
    made.Checked environment.vocabulary := by
  unfold checkedDefinition at accepted
  split at accepted
  · nomatch accepted
  next passes =>
    cases linking : environment.link item.name.position code calls with
    | error => rw [linking] at accepted; nomatch accepted
    | ok linked =>
      rw [linking] at accepted
      cases accepted
      have whole := Environment.inHand_of_link passes before.definitions linking
      exact {
        code := fun other same => by cases same; exact passes
        source := fun other same => by rw [(whole other same).1]
        linked := fun other same => (whole other same).2 }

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
  all_goals
    obtain ⟨⟨level, state⟩, -, accepted⟩ := of_bind accepted
    obtain ⟨left, -, accepted⟩ := of_bind accepted
    obtain ⟨same, -, accepted⟩ := of_bind accepted
    exact checked_of_checkedDefinition before accepted

theorem of_mem_append {α : Type} {holds : α → Prop} {entries : List α} {last : α}
    (before : ∀ entry ∈ entries, holds entry) (here : holds last) :
    ∀ entry ∈ entries ++ [last], holds entry := by
  intro entry member
  rcases List.mem_append.mp member with old | new
  · exact before entry old
  · cases List.mem_singleton.mp new
    exact here

/-- One more declaration keeps everything checked, and the vocabulary as it is. -/
theorem checked_of_declare {environment made : Environment} {item : Item}
    (accepted : declare environment item = .ok made) (before : environment.Checked) :
    made.Checked ∧ made.vocabulary = environment.vocabulary := by
  unfold declare at accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · obtain ⟨type, -, accepted⟩ := of_bind accepted
    cases accepted
    exact ⟨⟨before.definitions⟩, rfl⟩
  · obtain ⟨definition, given, accepted⟩ := of_bind accepted
    cases accepted
    have here := checked_of_define before given
    exact ⟨⟨of_mem_append before.definitions here⟩, rfl⟩
  · nomatch accepted

theorem checked_of_declareAll : ∀ {items : List Item} {environment made : Environment},
    declareAll environment items = .ok made → environment.Checked →
      made.Checked ∧ made.vocabulary = environment.vocabulary
  | [], _, _, accepted, before => by cases accepted; exact ⟨before, rfl⟩
  | _ :: _, _, _, accepted, before => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    obtain ⟨checked, same⟩ := checked_of_declare first before
    obtain ⟨last, others⟩ := checked_of_declareAll accepted checked
    exact ⟨last, others.trans same⟩

/-- **What an accepted text gives is checked** (`Definition.Checked`):

- the code of a definition whose body the text gives has passed `Def.check`;
- where the text gives the code of everything that a definition calls, `linked` is that code with
  what fills its slots, and it passes `Resolved.checked` in the vocabulary of the text.

It says nothing of a definition that is `= given` but that nothing is linked with it, nothing of
the meaning of the code, and not that the code says what the text says. -/
theorem checked_of_elaborate {vocabulary : Vocabulary} {text : List Nat} {made : Module}
    (accepted : elaborate vocabulary text = .ok made) :
    ∀ definition ∈ made.definitions, definition.Checked vocabulary := by
  obtain ⟨file, -, accepted⟩ := of_bind accepted
  obtain ⟨environment, declared, accepted⟩ := of_bind accepted
  cases accepted
  obtain ⟨checked, same⟩ := checked_of_declareAll declared ⟨fun _ member => nomatch member⟩
  cases environment
  cases same
  exact checked.definitions

end

end Quod.Frontend
