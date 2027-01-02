module

public import Quod.Cli.Rules.Function
public import Quod.Datum.Resolved
public import Quod.Printer.Source

/-!
# The code of a function as typed code

Typed code is the code of the text in a form that has its shapes in its types (`Function.typed`). A
law for all typed code says that a definition means the function that its typed code is, where the
kernel finds that it is the code of the definition. So what is printed here states nothing by
itself: beside it stands the function as an author writes it (`Function.function`), and wherever a
law is used Lean finds that the two functions are one.
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Printer

public section

variable [algebra : Algebra]

/-- A function of a text: its code with everything that it calls, and the names of its naturals and
of its parameters. The last three are read from the function that is printed
(`Function.marked`). -/
structure Function where
  name : String
  linked : Resolved
  naturals : List String
  parameters : List String
  /-- The classes of the unit that it computes by. -/
  classes : List Nat := []
  /-- The letters of the types of the unit that stand in it. -/
  letters : List String := []
  /-- The letters of the types whose values it compares. -/
  compared : List String := []

namespace Function

/-- A name of it as a term has it. The name of a check has a dot in it, and no variable has. -/
private def inTerm (name : String) : String :=
  if name.contains '.' then name else ofText name

/-- Its name as a term has it, with its marks. -/
def said (one : Function) : String :=
  (computed one.classes (word (inTerm one.name))).text

/-- The name of the theorem that says what function its typed code is. A prime stands there for an
underscore at the end of its own name: Mathlib refuses a name with two in a row. -/
def valued (one : Function) : String :=
  if one.name.endsWith "_" then s!"{one.name}value'" else s!"{one.name}_value"

/-- The same as a term has it. -/
def valuedSaid (one : Function) : String :=
  inTerm one.valued

/-- The same with each type of the unit that stands in it. -/
def atTypes (one : Function) (elements : Elements) : String :=
  one.said ++ elements.named one.letters

/-- The letters that stand in it and in no type of its parameters. -/
def hidden (one : Function) : List String :=
  one.letters.filter (Algebra.hidden one.linked.signature.parameters).contains

/-- Its name with those types alone that Lean does not find from its arguments. -/
def applied (one : Function) (elements : Elements) : String :=
  one.said ++ elements.named one.hidden

end Function

/-- What is written of code, by which one is found again. -/
def lineOf (code : Resolved) : String :=
  (resolvedWritten code).inLine false

/-- The functions in some slots. -/
def callsOf (functions : List Function) (slots : List (Resolved × List Size)) : List Function :=
  slots.map fun (filler, _) =>
    let line := lineOf filler
    (functions.find? fun one => lineOf one.linked = line).getD
      { name := nothing.text, linked := filler, naturals := [], parameters := [] }

/-- What is printed of one declaration of Lean: its lines, each of any length. -/
abbrev Declaration :=
  List String

/-! ## Typed code -/

/-- A size as the operations that build sizes write it, as an argument. -/
def sizeArgument (size : Size) : String :=
  (sizeWritten size).inLine true

/-- The sizes that a call gives. -/
def sizeList (sizes : List Size) : String :=
  listed (sizes.map fun size => (sizeWritten size).inLine false)

/-- The place of a value in scope, or of a function in its table, with its type found. -/
def place (position : Nat) : String :=
  s!"(.at {position} rfl)"

def places (positions : List Nat) : String :=
  s!"(.at {positions} rfl)"

/-- The sequences that a loop reads at its rounds. -/
def readings (positions : List Nat) : String :=
  positions.foldl (init := ".none") fun before position => s!"(.more {before} {place position})"

/-- The functions of truth values, in the order in which typed code has them. -/
def truthFunctions : List Key :=
  [Core.boolOr.key, Core.boolAnd.key, Core.boolNot.key]

/-- An expression as typed code. `which` says the function that is called, where nothing around the
code does. -/
def typedExpression (which : String := "") : Expression → String
  | .function called ⟨sizes, types⟩ arguments =>
    let size (position : Nat) := sizeArgument (sizes.getD position (.mk []))
    let argument (position : Nat) := place (arguments.getD position 0)
    if called = Core.sequenceGet.key then s!".get {size 0} {size 1} {argument 0}"
    else if called = Core.sequenceAppend.key then
      s!".append {size 0} {size 1} {argument 0} {argument 1}"
    else if called = Core.sequenceChunks.key then s!".chunks {size 0} {size 1} {argument 0}"
    else if called = Core.dataEq.key then
      s!".equal {((types.map flat).headD nothing).argument} {argument 0} {argument 1}"
    else match truthFunctions.idxOf? called, Algebra.find? called with
      | some position, _ => s!".truth {which}{place position} {places arguments}"
      | none, some (position, _) => s!".function {which}{place position} [] {places arguments}"
      | none, none => nothing.text
  | .natural (.literal value) => s!".natural {value}"
  | .boolean value => s!".boolean {value}"
  | .tuple items => s!".tuple {places items}"
  | .project whole position => s!".part {place whole} {place position}"
  | .sequence (first :: others) => s!".list {place first} {listed (others.map place)}"
  | _ => nothing.text

/-- A statement of typed code that reads the rest behind it. -/
def before (indent statement : String) (rest : List String) : List String :=
  s!"{indent}{statement} <|" :: rest

/-- The body of a loop between its head and what follows, two columns deeper and in brackets. -/
def bracketed (indent : String) (body : List String) : List String :=
  match body with
  | [] => []
  | first :: rest =>
    let opened := s!"{indent}  ({first.drop (indent.length + 2)}" :: rest
    opened.dropLast ++ [opened.getLastD "" ++ ") <|"]

/-- Typed code, a statement in each line. `call` says how a slot is called. -/
def typedBlock (call : Nat → String) (indent : String) : List Statement → Nat → List String
  | [], last => [s!"{indent}.result {place last}"]
  | .compute _ value :: rest, last =>
    before indent s!".compute ({typedExpression "" value})" (typedBlock call indent rest last)
  | .call _ slot sizes arguments :: rest, last =>
    before indent s!"{call slot} {sizeList sizes} {places arguments}"
      (typedBlock call indent rest last)
  | .branch _ .boolean position _ :: rest, last =>
    before indent s!".demand {place position}" (typedBlock call indent rest last)
  | .loop _ bound _ initial over _ (.mk inner given) :: rest, last =>
    s!"{indent}.loop {sizeArgument bound} {place initial} {readings over}" ::
      bracketed indent (typedBlock call (indent ++ "  ") inner given) ++
        typedBlock call indent rest last
  | _ :: _, _ => [nothing.text]

/-- The shapes of a function's parameters and of its result, before its body. -/
def typedHead (signature : Signature) : List String :=
  [s!"  parameters := {listed (signature.parameters.map (shape · |>.text))}",
    s!"  result := {(shape signature.result).text}", "  body :="]

namespace Function

/-- The function as typed code. -/
def typed (functions : List Function) (one : Function) : Declaration :=
  match one.linked with
  | .mk code _ _ _ slots _ =>
    let calls := callsOf functions slots
    let said (slot : Nat) : String := ((calls[slot]?).map (·.said)).getD nothing.text
    let .mk inner last := code.body
    [doc s!"`{one.name}` as typed code.",
        s!"def {one.name}.typed : Function primitives where"] ++ typedHead code.signature ++
      typedBlock (fun slot => s!".call {said slot}.typed.body") "    " inner last

end Function

/-- The letters of the types whose values some statements compare. -/
def comparedIn : List Statement → List String
  | [] => []
  | .compute _ (.function called statics _) :: rest =>
    (if called = Core.dataEq.key then Algebra.lettersOfAll statics.families else []) ++
      comparedIn rest
  | .loop _ _ _ _ _ _ (.mk inner _) :: rest => comparedIn inner ++ comparedIn rest
  | _ :: rest => comparedIn rest

namespace Function

/-- The naturals of a declaration of the text, as they stand after its name there. -/
def naturalsSaid (naturals : List String) : String :=
  if naturals.isEmpty then "" else s!"<{", ".intercalate naturals}>"

/-- The function that is read, over any types with the operations. It asks that the equality of each
type is decided whose values it compares, where `decided` is set. -/
def function (functions : List Function) (decided : Bool) (one : Function) : Declaration :=
  match one.linked with
  | .mk code _ _ _ slots _ =>
    let .mk inner last := code.body
    let here : Here :=
      { elements := .letters, naturals := one.naturals.map word, values := one.parameters }
    let values := (one.parameters.map fun name => Known.term (word name)).reverse
    let calls := (callsOf functions slots).map (·.applied .letters)
    let made := ((statements calls here values [] inner last).run []).1.short
    let value := made.value.phrase.text
    let whole := " ".intercalate (made.lets.map (·.2) ++ [value])
    let equality := if decided then Elements.decided one.compared else ""
    let typed := (one.parameters.zip code.signature.parameters).map fun (name, type) =>
      binder [orUnused whole name] (functionType here.elements type).text
    [doc s!"The function `{one.name}{naturalsSaid one.naturals}({
        ", ".intercalate one.parameters})`.",
      s!"def {one.name}{equality}{binder (one.naturals.map (orUnused whole)) "Nat"}{
        String.join typed} : {(functionType here.elements code.signature.result).text} :="] ++
      made.lets.map (fun (name, given) => s!"  let {name} := {given}") ++ [s!"  {value}"]

/-- The function with what is read from its text: by which classes of the unit it computes or calls
one that does, which letters stand in it, and of which of these it compares values. -/
def marked (functions : List Function) (one : Function) : Function :=
  match one.linked with
  | .mk code _ _ _ slots _ =>
    let .mk inner _ := code.body
    let text := " ".intercalate ((one.function functions false).drop 1)
    let compared := comparedIn inner ++ (callsOf functions slots).flatMap (·.compared)
    { one with
      classes := computedBy text, letters := Algebra.lettersIn text
      compared := algebra.letters.filter compared.contains }

end Function

end

end Quod.Cli.Rules
