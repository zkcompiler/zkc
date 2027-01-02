module

public import Quod.Cli.Rules.Phrase
public import Quod.Datum.Unit

/-!
# The unit that the code of a text is over

Typed code is over the functions of one unit. What these are in Lean is one module of the library
for each such unit: the types of the unit are a ring, or a ring and a module over it, and its
functions are the operations of these. An `Algebra` is what the printer knows of that module. The
caller gives it (`Quod.Cli.Rules.modulesOf`), everything here takes it as an instance, and no unit
has its name here.

Which functions code may call is read from the unit (`Algebra.rows`): those for which its record has
an operator, each with the types that the unit declares. A product of values of two types is the
multiple of the second by the first. No record says which function gives the element that a natural
is, so the entry does.

The types have names of three sorts (`Elements`): letters in a function of a text, which is over any
types with the operations; the types of an interpretation where a protocol runs; and the types at
numbers over which an author proves.
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

/-! ## What is said of a unit -/

/-- A type of a unit. -/
structure AlgebraType where
  key : Key
  /-- The letter for any type with the operations. -/
  letter : String
  /-- Its name at an interpretation: `Element`, where the type is `Element I`. -/
  name : String
  /-- The type at numbers, from what stands for each setting of the unit. -/
  atNumbers : (Key → Phrase) → Phrase

/-- A class of Lean that types of a unit have. -/
structure AlgebraClass where
  name : String
  /-- What an author has of it. -/
  given : String := name
  /-- The letters of its types, in the order of its arguments. -/
  letters : List String

/-- What is asked of a number over which an author proves. -/
inductive NumberKind where
  | prime
  /-- It is not zero. -/
  | positive
  deriving DecidableEq

/-- Words for a unit, in the comments of what is printed. -/
structure AlgebraWords where
  /-- The unit: `the arithmetic`. -/
  unit : String
  /-- What it is where its functions are the operations: `that of a ring`. -/
  lawful : String
  /-- Any types with the operations: `any ring`. -/
  any : String
  /-- The types that an author has: ``any field `F` ``. -/
  given : String
  /-- The types at numbers: `the residues of a prime`. -/
  atNumbers : String

/-- **A unit that the code of a text may be over**, and how the library has its types and functions.
The names are those of its namespace there, in which every such unit has `primitives`, `vocabulary`,
`carrier`, `Declared`, `past`, `means` and `unitAt`. -/
class Algebra where
  unit : UnitData
  record : UnitRecord
  /-- The namespace in the library. The module `Unsized` below it says what code over the unit
  means. -/
  space : Lean.Name
  types : List AlgebraType
  classes : List AlgebraClass
  /-- The functions of the unit as operations. -/
  operations : String
  /-- The class of the interpretations whose functions are these. -/
  lawful : String
  /-- The function that gives the element that a natural is. -/
  ofNatural : Option Key := none
  /-- The settings over which an author proves, with what is asked of each. The others have the
  numbers of the text. -/
  numbers : List (Key × NumberKind)
  /-- The setting that is the number of values of the type of a coin. -/
  counted : Key
  /-- The arguments of `carrier` at numbers, and the modules that say of which classes the types
  there are. -/
  carried : (Key → Phrase) → List Phrase
  instances : List Lean.Name
  /-- The module of the library that names primes, and their names below the name of its folder. -/
  primesModule : Lean.Name
  primes : List (Nat × String)
  words : AlgebraWords

/-! ## Its functions -/

/-- What a function of a unit is as a term. -/
inductive Operator where
  | sum
  | difference
  | product
  /-- The multiple of the second value by the first. -/
  | multiple
  /-- The element that a natural is. -/
  | natural

/-- A function of a unit that code may call. One whose operator has no term has none here. -/
structure Row where
  key : Key
  parameters : List Ty
  result : Ty
  operator : Option Operator

/-- The term that an operator of a text is, between values of these types. -/
def operatorOf (operator : UnitOperator) (parameters : List Ty) : Option Operator :=
  match operator, parameters with
  | .plus, [one, other] => if one = other then some .sum else none
  | .minus, [one, other] => if one = other then some .difference else none
  | .times, [one, other] => if one = other then some .product else some .multiple
  | _, _ => none

namespace Algebra

variable [algebra : Algebra]

/-- **The functions that code over the unit may call**: those with an operator, in the order of the
record, and behind them the one of a natural. Typed code finds a function by its place here, which
is that in the table of the library. -/
def rows : List Row :=
  (algebra.record.operators.map fun (operator, key) => (key, operatorOf operator)).map row ++
    (algebra.ofNatural.map fun key => row (key, fun _ => some .natural)).toList
where
  row : Key × (List Ty → Option Operator) → Row
    | (key, operator) =>
      match algebra.unit.owned.functions.find? (·.key = key) with
      | some one => ⟨key, one.parameters, one.result, operator one.parameters⟩
      | none => ⟨key, [], .tuple [], none⟩

/-- A function that code may call, with its place, its operator and its types. -/
def find? (called : Key) : Option (Nat × Operator × Row) :=
  rows.zipIdx.findSome? fun (one, place) =>
    if one.key = called then one.operator.map (place, ·, one) else none

/-! ## Its names -/

/-- Its namespace by the name that it has where the library is open. -/
def short : String :=
  match algebra.space with
  | .str _ last => last
  | _ => nothing.text

/-- A name of its namespace, where that is not open. -/
def named (name : String) : String :=
  s!"{short}.{name}"

/-- The module of the library that says what code over the unit means. -/
def module : Lean.Name :=
  .str algebra.space "Unsized"

/-- The letters of its types. -/
def letters : List String :=
  algebra.types.map (·.letter)

/-- After these a printed line is not broken: a letter stays with what it is, and the name of a type
with its interpretation. -/
def joining : List String :=
  letters.map (" " ++ ·) ++ algebra.types.map (·.name)

/-- The type that coins are drawn from. -/
def coin : Key :=
  ((algebra.unit.owned.types.find? (·.coin)).map (·.key)).getD (.ofBytes ⟨#[]⟩)

mutual

/-- The letters of the types of the unit in a type, as often as they stand there. -/
def lettersOf : Ty → List String
  | .primitive key => ((algebra.types.find? (·.key = key)).map (·.letter)).toList
  | .sequence item _ => lettersOf item
  | .tuple items => lettersOfAll items
  | _ => []
termination_by structural type => type

def lettersOfAll : List Ty → List String
  | [] => []
  | item :: rest => lettersOf item ++ lettersOfAll rest
termination_by structural items => items

end

/-- The letters in a text. -/
def lettersIn (text : String) : List String :=
  letters.filter (uses text)

/-- The letters that stand in none of some types. Lean does not find them from values of these. -/
def hidden (types : List Ty) : List String :=
  letters.filter (!(lettersOfAll types).contains ·)

/-! ## Its classes -/

/-- The classes of which something holds, by their positions. -/
private def classesWhere (holds : AlgebraClass → Bool) : List Nat :=
  algebra.classes.zipIdx.filterMap fun (one, position) => if holds one then some position else none

/-- The classes that an operation has a use of between values of types with these letters. -/
def classesOver (letters : List String) : List Nat :=
  classesWhere fun one => one.letters.all letters.contains

/-- The classes that the zero of each of these letters is of. -/
def classesOfZero (letters : List String) : List Nat :=
  classesWhere fun one => match one.letters with
    | [letter] => letters.contains letter
    | _ => false

/-! ## Its numbers -/

/-- The name of a setting or of a type. -/
def nameOf (key : Key) : String :=
  key.name?.getD nothing.text

/-- The names of the numbers over which an author proves. -/
def numberNames : List String :=
  algebra.numbers.map (nameOf ·.1)

/-- The words that printed statements and proofs take as names of their own, those of the numbers
among them. -/
def ownNames : List String :=
  numberNames ++ ownWords

/-- The constants of the unit in printed terms, which have their names there without its
namespace. -/
def unitNames : List String :=
  let atNumbers := algebra.types.map (·.atNumbers) ++ [fun number => tuple
    ((algebra.carried number).map (·.text))]
  [short, "Declared", "past", "primitives", algebra.operations, algebra.lawful] ++
    algebra.types.map (·.name) ++ algebra.classes.flatMap (fun one => [one.name, one.given]) ++
    atNumbers.flatMap fun made => Rules.words (made fun _ => number 0).text

/-- The words of Lean and the constants of printed terms. -/
def termNames : List String :=
  unitNames ++ leanWords ++ constants

/-- Whether the printed rules have another use for this name, so that no static natural of a
protocol has it there: but for a number at its end it is a name of their terms, of a variable or of
a type, or one of three that are bound where the relations of an author are put. -/
def isVariable (name : String) : Bool :=
  (["round", "path", "indices", "I", "v"] ++ letters ++ ownNames ++ termNames).contains
    (name.dropEndWhile Char.isDigit).toString

/-- Whether nothing is printed of a protocol or of a record with this name: it is that of a
variable, a word of Lean or a part of a name that is printed. Mathlib refuses a name that has one
part twice. A protocol may have the name of a constant of the terms, since nothing that is printed
of it has that name alone. -/
def isTaken (name : String) : Bool :=
  isOwn (ownNames ++ declaredParts) name || (leanWords ++ openedSpaces).contains name

/-- The numbers over which an author proves before a statement, with what is asked of them. A prime
may have a name there. -/
def numbersBinder (binder : List String → String → String) (prime : String) : String :=
  binder numberNames "Nat" ++ String.join (algebra.numbers.map fun (setting, kind) =>
    match kind with
    | .prime => s!" [{prime}Fact {nameOf setting}.Prime]"
    | .positive => s!" [NeZero {nameOf setting}]")

/-- What stands for each setting where an author proves: a number by its name, or the one of the
text. -/
def numberAt (values : List Nat) (setting : Key) : Phrase :=
  if algebra.numbers.any (·.1 = setting) then word (nameOf setting) else
    (((algebra.record.settings.zip values).lookup setting).map number).getD nothing

/-- The unit at numbers. -/
def unitAt (number : Key → Phrase) : Phrase :=
  apply (named "unitAt") (algebra.record.settings.map number)

/-- The namespace in which the primes that have names are printed, which is open there. -/
def primesSpace : Lean.Name :=
  match algebra.primesModule with
  | .str space _ => space
  | name => name

end Algebra

/-! ## Names of the types where a phrase stands -/

/-- How the types of the unit are named where a phrase stands. -/
inductive Elements where
  /-- By their letters, in a function of a text. -/
  | letters
  /-- At an interpretation `I`. -/
  | meant
  /-- At numbers, from what stands for each setting. -/
  | atNumbers (number : Key → Phrase)

namespace Elements

variable [algebra : Algebra]

/-- What a type of the unit is there. -/
def of (elements : Elements) (one : AlgebraType) : Phrase :=
  match elements with
  | letters => word one.letter
  | meant => apply one.name [word "I"]
  | atNumbers number => one.atNumbers number

/-- The type with a key. -/
def type (elements : Elements) (key : Key) : Phrase :=
  ((algebra.types.find? (·.key = key)).map elements.of).getD nothing

/-- The type with a letter. -/
def letter (elements : Elements) (letter : String) : Phrase :=
  ((algebra.types.find? (·.letter = letter)).map elements.of).getD nothing

/-- The types of some letters by these names, as arguments, each after a space. -/
def named (elements : Elements) (letters : List String) : String :=
  String.join (letters.map fun one => s!" ({one} := {(elements.letter one).text})")

/-- A class of the unit as an assumption there, or what an author has of it. -/
def assumed (elements : Elements) (one : AlgebraClass) (isGiven : Bool := false) : String :=
  s!"[{(apply (if isGiven then one.given else one.name) (one.letters.map elements.letter)).text}]"

/-- All classes of the unit as assumptions there. -/
def assumptions (elements : Elements) (isGiven : Bool := false) : String :=
  " ".intercalate (algebra.classes.map (elements.assumed · isGiven))

/-- That the equality of each type is decided. -/
def decided (letters : List String) : String :=
  String.join (letters.map (s!" [DecidableEq {·}]"))

/-- Any types of some letters, with the operations that are between these and with their
equality. -/
def anyTypes (those : List String) : String :=
  implicit those "Type" ++ String.join (algebra.classes.map fun one =>
    if one.letters.all those.contains then s!" {letters.assumed one}" else "") ++ decided those

end Elements

end

end Quod.Cli.Rules
