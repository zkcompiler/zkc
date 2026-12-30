module

public import Quod.Cli.Rules.Here
public import Quod.Datum.Ty

/-!
# Types, and values at their lengths

A type of a text has lengths, and it is printed in three ways. The shape has none (`shape`), and the
type of the functions that are read has none either: a sequence there is a function of all naturals
(`functionType`). With its lengths it is a ground type of the language (`Here.ground`), whose values
are functions of the places (`Here.valueType`).

A value with its lengths goes to a function as `nth value`, which gives something at every natural
(`unsized`), and what the function gives is read at the places of its type (`sized`).
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

/-- A name of a unit's catalogue or of the language. -/
def keyOf (key : Key) : String :=
  s!"key% \"{key.name?.getD "‽"}\""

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
def functionType (elements : Phrase) : Ty → Phrase
  | .bool => word "Bool"
  | .nat | .bounded _ => word "Nat"
  | .primitive _ => elements
  | .sequence item _ => ⟨s!"Nat → {(functionType elements item).text}", .arrow⟩
  | .tuple items => product (items.map (functionType elements))
  | _ => nothing

/-- The elements of the field of an interpretation. -/
def elementsOfI : Phrase :=
  apply "Element" [word "I"]

/-! ## What is assumed of an interpretation

A module says it once, before its theorems. Lean refuses a theorem with an assumption that it has no
use of, so each theorem leaves these out. -/

/-- An assumption on an interpretation. -/
inductive Assumption where
  /-- Its vocabulary has the arithmetic. -/
  | declared
  /-- Its elements are a ring. -/
  | ring
  /-- Its functions of the field are those of this ring. -/
  | lawful
  /-- Its coins are drawn. -/
  | drawn
  deriving DecidableEq

def Assumption.text : Assumption → String
  | declared => "[Declared v]"
  | ring => "[Ring (Element I)]"
  | lawful => "[OfRing I]"
  | drawn => "[∀ type, SampleableType (CoinOf I type)]"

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
  | .primitive _ => here.elements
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

mutual

/-- Whether the values of a type have elements of the field in them. -/
def hasElement : Ty → Bool
  | .primitive _ => true
  | .sequence item _ => hasElement item
  | .tuple items => haveElement items
  | _ => false
termination_by structural type => type

def haveElement : List Ty → Bool
  | [] => false
  | item :: rest => hasElement item || haveElement rest
termination_by structural items => items

end

/-- A sequence as a function of all naturals, before what is made one. Behind the last item it is
zero, and the zero of the field is one of its operations. -/
def everywhere (item : Ty) : Phrase :=
  if hasElement item then computed (word "nth") else word "nth"

mutual

/-- A value of a type of the text as a function takes it: a sequence is a function of all
naturals. -/
def unsized (value : Phrase) : Ty → Phrase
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

mutual

/-- What a function gives, at the places of a type of the text. -/
def sized (value : Phrase) : Ty → Phrase
  | .sequence item _ =>
    let place := placeIn value.text
    function place (sized (apply value.text [word place]) item).text
  | .tuple items =>
    if items.any hasSequence then tuple (sizedParts value 0 items) else value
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
