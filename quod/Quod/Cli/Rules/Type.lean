module

public import Quod.Cli.Rules.Here
public import Quod.Datum.Ty

/-!
# Types, and values at their lengths

A type of a text has lengths, and it is printed in three ways. The shape has none (`shape`), and the
type of the functions that are read has none either: a sequence there is a function of all naturals
(`functionType`). With its lengths it is a ground type of the language (`Here.ground`), whose values
are functions of the places (`Here.valueType`). A type of the unit has in the last three the name
that it has where the phrase stands (`Elements`).

A value with its lengths goes to a function as `nth value`, which gives something at every natural
(`unsized`), and what the function gives is read at the places of its type (`sized`).
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-- A name of a unit's catalogue or of the language. -/
def keyOf (key : Key) : String :=
  s!"key% \"{key.name?.getD nothing.text}\""

/-! ## Types -/

/-- The shape of a type: the type without its lengths, as typed code has it. -/
def shape : Ty → Phrase
  | .bool => word ".bool"
  | .nat | .bounded _ => word ".nat"
  | .bytes => word ".bytes"
  | .primitive key => ⟨s!".primitive {keyOf key}", .application⟩
  | .sequence item _ => ⟨s!".sequence {(shape item).argument}", .application⟩
  | .tuple items => ⟨s!".tuple {listed (items.map (shape · |>.text))}", .application⟩
  | _ => nothing

/-- That the shape of a type has no sequence in it, part by part. -/
def flat : Ty → Phrase
  | .bool => word ".bool"
  | .nat | .bounded _ => word ".nat"
  | .bytes => word ".bytes"
  | .primitive _ => word ".primitive"
  | .tuple items =>
    items.foldr (init := word ".unit") fun one rest => apply ".pair" [flat one, rest]
  | _ => nothing

/-- A product of types. The empty tuple stands after the last part. -/
def product (types : List Phrase) : Phrase :=
  if types.isEmpty then word "Unit"
  else ⟨" × ".intercalate (types.map (·.at .application) ++ ["Unit"]), .joined⟩

/-- The type of a value in the functions that are read. -/
def functionType (elements : Elements) : Ty → Phrase
  | .bool => word "Bool"
  | .nat | .bounded _ => word "Nat"
  | .bytes => word "ByteArray"
  | .primitive key => elements.type key
  | .sequence item _ => ⟨s!"Nat → {(functionType elements item).text}", .arrow⟩
  | .tuple items => product (items.map (functionType elements))
  | _ => nothing

/-! ## What is assumed of an interpretation

A module says it once, before its theorems. Lean refuses a theorem with an assumption that it has no
use of, so each theorem leaves these out. -/

/-- An assumption on an interpretation. -/
inductive Assumption where
  /-- Its vocabulary has the unit. -/
  | declared
  /-- Its types of the unit have a class, the one at this position among those of the unit. -/
  | classed (position : Nat)
  /-- Its functions of the unit are the operations. -/
  | lawful
  /-- Its coins are drawn. -/
  | drawn
  deriving DecidableEq

namespace Assumption

def text : Assumption → String
  | declared => "[Declared v]"
  | classed position =>
    ((algebra.classes[position]?).map Elements.meant.assumed).getD nothing.text
  | lawful => s!"[{algebra.lawful} I]"
  | drawn => "[∀ type, SampleableType (CoinOf I type)]"

/-- That the types of the unit have its classes, but for some. -/
def classedBut (used : List Nat) : List Assumption :=
  ((List.range algebra.classes.length).filter (!used.contains ·)).map .classed

/-- What is assumed of an interpretation but for its coins, without the classes by which something
in a text is computed. -/
def ofMeaning (text : String := "") : List Assumption :=
  .declared :: classedBut (computedBy text) ++ [.lawful]

end Assumption

/-- The line before a theorem that has no use of some assumptions. -/
def leavingOut (unread : List Assumption) : List String :=
  if unread.isEmpty then [] else [s!"omit {" ".intercalate (unread.map (·.text))} in"]

namespace Here

/-- A type of the text as a ground type of the language. -/
def ground (here : Here) : Ty → Phrase
  | .bool => word ".bool"
  | .nat => word ".nat"
  | .bytes => word ".bytes"
  | .primitive key => ⟨s!".primitive {keyOf key}", .application⟩
  | .bounded size => ⟨s!".bounded {(here.size size).argument}", .application⟩
  | .sequence item size =>
    let name := here.place
    let count := here.size size
    let inner := ((here.round count (word s!"{name}.val")).ground item).text
    ⟨s!".sequence {count.argument} fun {orBlank inner name} => {inner}", .free⟩
  | .tuple items => ⟨s!".tuple {listed (items.map (here.ground · |>.text))}", .application⟩
  | _ => nothing

/-- The type of the values of a type of the text. -/
def valueType (here : Here) : Ty → Phrase
  | .bool => word "Bool"
  | .nat => word "Nat"
  | .bytes => word "ByteArray"
  | .primitive key => here.elements.type key
  | .bounded size => apply "Fin" [here.size size]
  | .sequence item size =>
    let name := here.place
    let places := apply "Fin" [here.size size]
    let inner := ((here.round (here.size size) (word s!"{name}.val")).valueType item).text
    ⟨if uses inner name then s!"({name} : {places.text}) → {inner}"
      else s!"{places.text} → {inner}", .arrow⟩
  | .tuple items => product (items.map here.valueType)
  | _ => nothing

/-- The type of the values of a type of the text, before an arrow. -/
def beforeArrow (here : Here) (type : Ty) : String :=
  (here.valueType type).at .joined

/-- A value of a type of the text as a value of the language. -/
def encoded (here : Here) (type : Ty) (value : String) : String :=
  s!"encode I.carrier {(here.ground type).argument} {value}"

end Here

/-! ## Values at their lengths -/

/-- A sequence as a function of all naturals, before what is made one. Behind the last item it is
zero, and the zero of a type of the unit is of a class. -/
def everywhere (item : Ty) : Phrase :=
  computed (Algebra.classesOfZero (Algebra.lettersOf item)) (word "nth")

mutual

/-- A value of a type of the text as a function takes it: a sequence is a function of all
naturals. -/
def unsized (value : Phrase) : Ty → Phrase
  | .sequence (.tuple []) _ => apply (everywhere (.tuple [])).text [value]
  | .sequence item _ =>
    let place := word (placeIn value.text)
    let inner := unsized (apply value.text [place]) item
    if inner.text = s!"{value.text} {place.text}" then apply (everywhere item).text [value]
    else ⟨s!"{(everywhere item).text} fun {place.text} => {inner.text}", .free⟩
  | .bounded _ => word s!"{value.argument}.val"
  | .tuple items => tuple (unsizedParts value 0 items)
  | _ => value
termination_by structural type => type

def unsizedParts (value : Phrase) (position : Nat) : List Ty → List String
  | [] => []
  | item :: rest =>
    (unsized (value.part position) item).text :: unsizedParts value (position + 1) rest
termination_by structural items => items

end

def hasSequence : Ty → Bool
  | .sequence _ _ => true
  | .tuple items => items.any hasSequence
  | _ => false

/-- Whether an `index` stands in a type. -/
def hasIndex : Ty → Bool
  | .bounded _ => true
  | .sequence item _ => hasIndex item
  | .tuple items => items.any hasIndex
  | _ => false

/-- What a function gives has the lengths of a type, where there is no `index` in it. A function
gives a natural for one. -/
def atBounds (type : Ty) (value : Phrase) : Phrase :=
  if hasIndex type then
    wordless "nothing says that a natural there is below the bound of an `index`"
  else value

mutual

/-- What a function gives, at the places of a type of the text. -/
def sized (value : Phrase) : Ty → Phrase
  | .bounded size => atBounds (.bounded size) value
  | .sequence item _ =>
    let place := placeIn value.text
    function place (sized (apply value.text [word place]) item).text
  | .tuple items =>
    if items.any fun item => hasSequence item || hasIndex item then
      tuple (sizedParts value 0 items)
    else value
  | _ => value
termination_by structural type => type

def sizedParts (value : Phrase) (position : Nat) : List Ty → List String
  | [] => []
  | item :: rest =>
    (sized (value.part position) item).text :: sizedParts value (position + 1) rest
termination_by structural items => items

end

end

end Quod.Cli.Rules
