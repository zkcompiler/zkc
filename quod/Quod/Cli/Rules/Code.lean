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

/-- A function of a text: its code with everything that it calls, and the names of its naturals and
of its parameters. -/
structure Function where
  name : String
  linked : Resolved
  naturals : List String
  parameters : List String
  /-- Whether it computes with elements of the field. -/
  isComputing : Bool := false

/-- The name of a function as a term has it, with its marks. The name of a check has a dot in it,
and no variable has. -/
def Function.said (one : Function) : String :=
  let name := if one.name.contains '.' then one.name else ofText one.name
  if one.isComputing then (computed (word name)).text else name

/-- What is written of code, by which one is found again. -/
def lineOf (code : Resolved) : String :=
  (resolvedWritten code).inLine false

/-- The functions of the field that a text calls. Their places in this list are those in the tables
of the laws. -/
def fieldFunctions : List String :=
  ["field.add", "field.sub", "field.mul", "field.of"]

/-- The names of the functions in some slots. -/
def callsOf (functions : List Function) (slots : List (Resolved × List Size)) : List String :=
  slots.map fun (filler, _) =>
    let line := lineOf filler
    ((functions.find? fun one => lineOf one.linked = line).map (·.said)).getD nothing.text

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
    else match fieldFunctions.findIdx? (some · = called.name?) with
      | some position => s!".function {which}{place position} [] {places arguments}"
      | none => nothing.text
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
    let .mk inner last := code.body
    [doc s!"`{one.name}` as typed code.",
        s!"def {one.name}.typed : Function primitives where"] ++ typedHead code.signature ++
      typedBlock (fun slot => s!".call {calls.getD slot nothing.text}.typed.body") "    " inner last

end Function

/-- Whether some statements compare elements of the field. -/
def compares : List Statement → Bool
  | [] => false
  | .compute _ (.function called _ _) :: rest => called = Core.dataEq.key || compares rest
  | .loop _ _ _ _ _ _ (.mk inner _) :: rest => compares inner || compares rest
  | _ :: rest => compares rest

/-- The functions that compare elements of the field, or call one that does. Each stands behind
those that it calls. -/
def comparing (functions : List Function) : List String :=
  functions.foldl (init := []) fun found one =>
    match one.linked with
    | .mk code _ _ _ slots _ =>
      let .mk inner _ := code.body
      if compares inner || (callsOf functions slots).any found.contains then found ++ [one.said]
      else found

namespace Function

/-- The naturals of a declaration of the text, as they stand after its name there. -/
def naturalsSaid (naturals : List String) : String :=
  if naturals.isEmpty then "" else s!"<{", ".intercalate naturals}>"

/-- The function that is read, over any type `F` with the arithmetic. One of `comparing` asks that
the equality of its elements is decided. -/
def function (functions : List Function) (comparing : List String) (one : Function) :
    Declaration :=
  match one.linked with
  | .mk code _ _ _ slots _ =>
    let .mk inner last := code.body
    let here : Here :=
      { elements := word "F", naturals := one.naturals.map word, values := one.parameters }
    let values := (one.parameters.map fun name => Known.term (word name)).reverse
    let made := ((statements (callsOf functions slots) here values [] inner last).run []).1.short
    let value := made.value.phrase.text
    let whole := " ".intercalate (made.lets.map (·.2) ++ [value])
    let equality := if comparing.contains one.said then " [DecidableEq F]" else ""
    let typed := (one.parameters.zip code.signature.parameters).map fun (name, type) =>
      binder [orUnused whole name] (functionType here.elements type).text
    [doc s!"The function `{one.name}{naturalsSaid one.naturals}({
        ", ".intercalate one.parameters})`.",
      s!"def {one.name}{equality}{binder (one.naturals.map (orUnused whole)) "Nat"}{
        String.join typed} : {(functionType here.elements code.signature.result).text} :="] ++
      made.lets.map (fun (name, given) => s!"  let {name} := {given}") ++ [s!"  {value}"]

/-- The function, with whether it computes with elements of the field or calls one that does. -/
def marked (functions : List Function) (one : Function) : Function :=
  { one with isComputing := computes (" ".intercalate (one.function functions [])) }

end Function

end

end Quod.Cli.Rules
