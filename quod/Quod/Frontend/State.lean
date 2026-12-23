module

public import Quod.Datum.Check.Code
public import Quod.Frontend.Type

/-!
# The state of an elaboration

The elaboration of a body goes through it in order and keeps what is in scope: the values, each
with its type, and what each name stands for. A name stands for a value or for a part of one. To
give a name to a value that is there, or to a part, makes no statement; a part is computed where
its name is read, each time that it is read.

**Nothing that the text says is without a trace.** A name that is given in that way and that
nothing reads would leave none, so it is refused, and so is a `mut` that nothing updates. Each
statement is checked by the datum's own check where it is made, so what the check refuses is
refused at its place in the text.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- What a name stands for: a value, by its distance from the start of the scope, or the part of
it at a path. -/
structure Binding where
  level : Nat
  path : List Nat := []

/-- A name that is declared with `mut`. -/
structure Mutable where
  name : Name
  updated : Bool := false

/-- What an elaboration has made and has in scope. -/
structure State where
  scope : Scope
  /-- How many public naturals are in scope: two for each loop around. -/
  indices : Nat := 0
  /-- The type of each value in scope, the latest first. -/
  context : List Ty
  names : List (Key × Binding)
  /-- The names declared with `mut`, the first declared first. -/
  mutables : List Mutable := []
  /-- The names that are given with no statement and that nothing has read. -/
  unread : List Name := []
  /-- The items at the round of the sequences that the loops around read: the sequence, the index
  of the loop, and the value. -/
  items : List (Key × Key × Nat) := []
  /-- The statements made, the latest first. -/
  statements : List Statement := []
  /-- What fills each slot: the name of the definition that is called, and its signature. -/
  slots : List (Key × Signature) := []
  /-- The operations that are asked, in the order of their first use. -/
  asked : List OperationKey := []

/-- A step of an elaboration. -/
abbrev Elab (α : Type) := StateT State (Except Refusal) α

/-- Refuse the text at a place. -/
def reject {α : Type} (position : Position) (rule : Rule) : Elab α := fun _ =>
  refuse position rule

/-- The static naturals in scope, where the names of the values are in use. -/
def State.statics (state : State) : Scope :=
  { state.scope with taken := state.names.map (·.1) ++ state.scope.taken }

/-- What is read of a text without the values in scope. -/
def static {α : Type} (read : Scope → Except Refusal α) : Elab α := do
  read (← get).statics

/-! ## Values -/

/-- The distance of a value from its use, for its distance from the start. -/
def placeOf (level : Nat) : Elab Nat := return (← get).context.length - 1 - level

/-- The latest value. -/
def latest : Elab Nat := return (← get).context.length - 1

/-- The type of a value. The empty variant, which no value has, stands for a value that is out of
scope, and the elaboration makes none. -/
def typeAt (level : Nat) : Elab Ty := do
  return (← get).context.getD (← placeOf level) (.variant [])

/-- The types of values. -/
def typesAt : List Nat → Elab (List Ty)
  | [] => return []
  | level :: rest => do return (← typeAt level) :: (← typesAt rest)

/-- The distances of values from their use. -/
def placesOf : List Nat → Elab (List Nat)
  | [] => return []
  | level :: rest => do return (← placeOf level) :: (← placesOf rest)

/-- The operations that a body may ask: those that the units declare, and the queries of their
kinds. What a role says, hears, draws and samples is a statement of its own in a text. -/
def askable (vocabulary : Vocabulary) : Interface :=
  ⟨vocabulary.operations.map (·.key) ++ vocabulary.kinds.map fun kind => .ofKind kind.key .query,
    []⟩

/-- One more statement, checked where it stands: the value that it binds. -/
def make (environment : Environment) (naturals : Nat) (position : Position)
    (statement : Statement) : Elab Nat := do
  let state ← get
  let place : Place := ⟨environment.vocabulary, naturals, [], [], state.slots.map (·.2),
    [], false, none⟩
  match place.checkStatement (askable environment.vocabulary) state.indices state.context
      statement with
  | .error why => reject position (.check why)
  | .ok _ =>
    set { state with
      context := statement.type :: state.context
      statements := statement :: state.statements }
    latest

/-! ## Names -/

/-- A name that is given stands for nothing else: for no value, static natural or index in scope,
and for no declaration. -/
def fresh (name : Name) : Elab Unit := do
  if (← get).statics.uses name.key then reject name.position .used

/-- Give a name to a value or a part. -/
def bindName (key : Key) (binding : Binding) : Elab Unit :=
  modify fun state => { state with names := (key, binding) :: state.names }

/-- Say that a name is given with no statement. -/
def owe (name : Name) : Elab Unit :=
  modify fun state => { state with unread := state.unread ++ [name] }

/-- Say that a name is read. -/
def read (key : Key) : Elab Unit :=
  modify fun state => { state with unread := state.unread.filter (·.key ≠ key) }

/-- What a name stands for, if it stands for a value. The name is read. -/
def lookup? (key : Key) : Elab (Option Binding) := do
  match (← get).names.find? (·.1 = key) with
  | some (_, binding) => read key; return some binding
  | none => return none

/-- What the name of a value stands for. -/
def lookup (name : Name) : Elab Binding := do
  match ← lookup? name.key with
  | some binding => return binding
  | none => reject name.position (.unknown .value)

/-- The slot of a definition that the body calls. The first call gives it. -/
def slotOf (definition : Definition) : Elab Nat := do
  let state ← get
  match state.slots.findIdx? (·.1 = definition.name) with
  | some slot => return slot
  | none =>
    set { state with slots := state.slots ++ [(definition.name, definition.signature)] }
    return state.slots.length

/-- Say that the body asks operations. -/
def asks (keys : List OperationKey) : Elab Unit :=
  modify fun state => { state with
    asked := state.asked ++ keys.filter fun key => !state.asked.contains key }

/-- The end of a scope that started in the state `outer`: each name that was given in it with no
statement is read, and each that was declared with `mut` is updated. -/
def leave (outer : State) : Elab Unit := do
  let state ← get
  match state.unread.find? fun name => !outer.names.any (·.1 = name.key) with
  | some name => reject name.position .idle
  | none =>
    match (state.mutables.drop outer.mutables.length).find? fun entry => !entry.updated with
    | some entry => reject entry.name.position .neverUpdated
    | none => return ()

end

end Quod.Frontend
