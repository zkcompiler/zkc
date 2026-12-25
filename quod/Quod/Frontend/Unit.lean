module

public import Quod.Datum.Check.Vocabulary
public import Quod.Datum.Selection
public import Quod.Frontend.Type

/-!
# The units that a text uses

A text says which units it uses, each by its name and its version: `use arithmetic 1`. It says
nothing else of a unit. What a unit declares, and the functions that its operators stand for, are
data that are given beside the text (`TextUnit`). A unit whose declarations depend on numbers, as
the width of a hash, is given at its numbers.

The vocabulary of a text is what its units declare, dependencies among it, in increasing order of
keys. Two units may declare one type, function, operation or kind if they declare it alike. A name
may stand for one of each: the place in a text says which of the four it names.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A unit that a text can use: its declarations, and the function that each of its operators
stands for. -/
structure TextUnit where
  declarations : UnitData
  operators : List (Operator × Key) := []

/-! ## The vocabulary -/

/-- A list in increasing order of keys with one more entry. An entry of the list is not listed
twice, and another entry with the key of one of the list is refused with that key. -/
def inserted {α : Type} [DecidableEq α] (key : α → Key) (entry : α) :
    List α → Except Key (List α)
  | [] => .ok [entry]
  | first :: rest =>
    if key entry = key first then
      if entry = first then .ok (first :: rest) else .error (key entry)
    else if (key entry).code < (key first).code then .ok (entry :: first :: rest)
    else (inserted key entry rest).map (first :: ·)

/-- A list in increasing order of keys with the entries of another. -/
def together {α : Type} [DecidableEq α] (key : α → Key) (all : List α) :
    List α → Except Key (List α)
  | [] => .ok all
  | entry :: rest => do together key (← inserted key entry all) rest

/-- The key by which a listed operation is ordered. A vocabulary that lists an operation of a kind
does not pass the check, whatever its order. -/
def operationKey (operation : OperationDecl) : Key := operation.key.listed?.getD ⟨0⟩

/-- What two vocabularies declare, or the key of a type, a function, an operation or a kind that
they declare in two ways. -/
def joinedVocabulary (first second : Vocabulary) : Except Key Vocabulary := do
  return {
    types := ← together (·.key) first.types second.types
    functions := ← together (·.key) first.functions second.functions
    operations := ← together operationKey first.operations second.operations
    kinds := ← together (·.key) first.kinds second.kinds }

/-! ## The operators -/

/-- What an operator of a unit stands for: a function of the unit on two values, with no static
argument. -/
def TextUnit.meaning? (unit : TextUnit) (operator : Operator) (function : Key) : Option Meaning :=
  match operator, unit.declarations.owned.functions.find? (·.key = function) with
  | .plus, some declaration | .minus, some declaration | .times, some declaration
  | .power, some declaration =>
    match declaration.parameters with
    | [left, right] =>
      if declaration.statics = ⟨0, []⟩ then
        some ⟨operator, left, right, function, declaration.result⟩
      else none
    | _ => none
  | _, _ => none

/-- The meanings of the operators with those of a unit. -/
def meaningsWith (position : Position) (unit : TextUnit) (all : List Meaning) :
    List (Operator × Key) → Except Refusal (List Meaning)
  | [] => .ok all
  | (operator, function) :: rest =>
    match unit.meaning? operator function with
    | none => refuse position (.operatorOf function)
    | some made =>
      match all.find? fun other =>
        other.operator = operator && other.left = made.left && other.right = made.right with
      | some other =>
        if other = made then meaningsWith position unit all rest
        else refuse position (.twoMeanings function)
      | none => meaningsWith position unit (all ++ [made]) rest

/-! ## The uses of a text -/

/-- The declarations around a text with those of one more unit. -/
def Environment.using (environment : Environment) (units : List TextUnit) (item : UseItem) :
    Except Refusal Environment := do
  let position := item.name.position
  let some unit := units.find? (·.declarations.name = ⟨item.name.key, item.version⟩)
    | match units.find? (·.declarations.name.key = item.name.key) with
      | some other => refuse position (.otherVersion other.declarations.name.version)
      | none => refuse position (.unknown .unit)
  match joinedVocabulary environment.vocabulary unit.declarations.fragment with
  | .error key => refuse position (.twoDeclarations key)
  | .ok vocabulary =>
    match vocabulary.check with
    | .error why => refuse position (.check why)
    | .ok _ =>
      return { environment with
        vocabulary
        meanings := ← meaningsWith position unit environment.meanings unit.operators }

/-- The declarations around a text with those of the units that it uses. -/
def Environment.usingAll (units : List TextUnit) :
    Environment → List UseItem → Except Refusal Environment
  | environment, [] => .ok environment
  | environment, first :: rest => do usingAll units (← environment.using units first) rest

end

end Quod.Frontend
