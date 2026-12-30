module

public import Quod.Frontend.Code
public import Quod.Frontend.Kind
public import Quod.Frontend.Parse
public import Quod.Frontend.Relation
public import Quod.Frontend.Scheme

/-!
# From a text to its declarations

`elaborateWith` reads a text beside what the units that it can use declare and beside records of
units, which say the operators of a unit and what a deployment can use. It gives the kinds of
oracle message, the types, the definitions, the protocols, the relations and the schemes that the
text declares, or one place at which the text is refused. A text that breaks two rules is refused
for the one that the reading meets first, and that place need not be the first in the text: the uses
of a deployment are read before its carrier. The vocabulary of the text is what the units in its
lines with `use` declare, with the kinds of its lines with `kind`. A declaration speaks of the
declarations that stand before it. Two declarations have two names, and neither is the name of a
declaration of a unit.

The code of a definition and the description of a protocol declare what they mention, and what one
of these declarations mentions, and nothing else of the vocabulary of the text (`Def.least`,
`Description.least`). What holds of everything that an accepted text gives is in
`Quod.Frontend.File.Laws`.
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

/-- What stands around the declarations of a tree: the records of units, what the units that the
tree uses declare, and its kinds of oracle message. -/
def Environment.around (units : List UnitData) (records : List UnitRecord) (file : File) :
    Except Refusal Environment := do
  (← Environment.usingAll units { vocabulary := ⟨[], [], [], []⟩, records } file.uses).withKinds
    file.kinds

/-- **The declarations of a tree**, beside the units that it can use and the records of units. -/
def Environment.ofFile (units : List UnitData) (records : List UnitRecord) (file : File) :
    Except Refusal Environment := do
  declareAll (← Environment.around units records file) file.items

/-- What a tree says, beside the units that it can use and the records of units. -/
def elaborateFile (units : List UnitData) (records : List UnitRecord) (file : File) :
    Except Refusal Module := do
  let made ← Environment.ofFile units records file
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
  elaborateFile units records (← parse text)

end

end Quod.Frontend
