module

public import Quod.Cli.Rules.Step

/-!
# The steps of roles that speak

What a role that speaks holds is a function of all naturals: it computes with the item of a sequence
at any place, and no proof that the place is below the length stands in between. What everyone holds
is a value at its lengths, as in the facts of the steps that everyone takes.

So a step that reads such a function has a fact of its own (`P.known1_2`): what a computation gives,
or that a told check passes just where the function of the text is true. The laws are those of the
steps that everyone takes, which are of whatever the code reads of its arguments.
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Printer

public section

variable [algebra : Algebra]

/-! ## Values where roles speak -/

/-- Whether the values of a type are the same with their lengths and without them. -/
def plain : Ty → Bool
  | .sequence _ _ | .bounded _ => false
  | .tuple items => items.all plain
  | _ => true

/-- A value in the scope of roles that speak. -/
structure Voiced where
  type : Ty
  known : Known
  /-- Whether it is a function of all naturals, and not a value at the lengths of its type. -/
  free : Bool
  /-- The name for it in a fact that reads it. -/
  title : String
  /-- The variable that it is, where it is one. -/
  name : Option String := none

instance : Inhabited Voiced :=
  ⟨{ type := .bool, known := .none, free := true, title := "value" }⟩

namespace Voiced

/-- Whether nothing has to be said between the value and what a function reads of it. -/
def direct (one : Voiced) : Bool :=
  one.free || plain one.type

/-- The value at the lengths of its type. -/
def sized (one : Voiced) : Phrase :=
  if one.free && !plain one.type then atBounds one.type (one.known.sized one.type)
  else one.known.phrase

/-- The value as a function reads it. -/
def unsized (one : Voiced) : Known :=
  if one.direct then one.known else .ofSized one.known.phrase one.type

end Voiced

/-- A term with its type said, where Lean does not find the type from the term. -/
def ascribed (one : Phrase) (type : String) : Phrase :=
  let text := unmarked one.text
  if (one.rank = .application || one.rank = .word) &&
      !text.startsWith "nth " && !text.startsWith "(" then one
  else ofType one.text type

/-- The proof that a type with its lengths has the shape of the type. -/
def fits : Ty → Phrase
  | .primitive _ => word "rfl"
  | .sequence item _ => function "_" (fits item).text
  | .tuple items => word s!"⟨{", ".intercalate (items.map (fits · |>.text) ++ ["trivial"])}⟩"
  | _ => word "trivial"

/-! ## What a fact reads -/

/-- A value that a fact reads: a name, its type, and whether it is a function of all naturals. -/
structure Read where
  name : String
  type : Ty
  free : Bool

namespace Read

def binder (here : Here) (one : Read) : String :=
  Rules.binder [one.name]
    (if one.free then functionType .meant one.type else here.valueType one.type).text

/-- It at the lengths of its type. -/
def sized (one : Read) : Phrase :=
  if one.free then Rules.sized (word one.name) one.type else word one.name

/-- It as a function reads it. -/
def unsized (one : Read) : Phrase :=
  if one.free then word one.name else Rules.unsized (word one.name) one.type

end Read

/-- The values that are read, as the code has them. -/
def sizedAll (reads : List Read) : String :=
  (tuple (reads.map (·.sized.text))).text

/-- The values that are read, as a function has them. -/
def unsizedAll (reads : List Read) : String :=
  (tuple (reads.map fun one =>
    if one.free || plain one.type then one.unsized.text
    else (ascribed one.unsized (functionType .meant one.type).text).text)).text

/-- The values that are read, where they stand, and how the code reads each. -/
def readAs (positions : List Nat) (reads : List Read) : String :=
  s!"{sizedAll reads} {readingProof positions} (known := {unsizedAll reads}) {
    waysOf (reads.map (·.free))}"

/-! ## Steps -/

/-- A function of the text over the types here. Lean finds letters from its arguments, but for one
that stands in none. -/
def Here.function (here : Here) (one : Function) : String :=
  match here.elements with
  | .letters => one.applied .letters
  | elements => one.atTypes elements

/-- A step that everyone or a role that speaks takes: its place, the names of the naturals there and
what is in scope before it. -/
structure SpokenStep where
  text : Text
  protocol : Protocol
  path : List Nat
  here : Here
  scope : List Voiced
  step : Step

namespace SpokenStep

/-- What the step computes or calls, where it is no check. -/
def action (one : SpokenStep) : Option Action :=
  match one.step with
  | .shared action | .own _ action => some action
  | _ => none

/-- Whether one role alone takes it. -/
def isOwn (one : SpokenStep) : Bool :=
  match one.step with
  | .own _ _ => true
  | _ => false

/-- The positions of the values that it reads. -/
def positions (one : SpokenStep) : List Nat :=
  match one.step with
  | .shared (.compute _ value) | .own _ (.compute _ value) => positionsOf value
  | .shared (.call _ _ _ positions) | .own _ (.call _ _ _ positions) => positions
  | .tell _ _ positions => positions
  | _ => []

/-- The values that it reads. -/
def values (one : SpokenStep) : List Voiced :=
  one.positions.map (one.scope.getD · default)

/-- Whether it puts values together or takes one apart. -/
def isStructure (one : SpokenStep) : Bool :=
  match one.action with
  | some (.compute _ value) => (structureProof value).isSome
  | _ => false

/-- Whether its fact is one of those of the steps that everyone takes: everyone takes it, and it
reads values at their lengths or puts together or takes apart what everyone holds. -/
def isShared (one : SpokenStep) : Bool :=
  !one.isOwn && (one.isStructure || one.values.all fun value => !value.free || plain value.type)

/-- How its fact says the public naturals. -/
def said (one : SpokenStep) : Said :=
  saidAt one.protocol.naturals one.here (one.scope.map (·.type)) one.step

/-- The function of the text in a slot, at sizes and at the values that the step reads. -/
def called (one : SpokenStep) (slot : Nat) (static : List Size) : Phrase :=
  match one.protocol.function one.text slot with
  | none => nothing
  | some made => apply (one.here.function made)
      (static.map one.here.size ++ one.values.map (·.unsized.phrase))

/-- What the step gives. -/
def gives (one : SpokenStep) : Voiced :=
  let own := if one.isOwn then "own" else "value"
  match one.action with
  | some (.compute type value) =>
    let made := expression one.here (one.scope.map (·.unsized)) value
    if !one.isStructure then { type, known := made, free := true, title := own }
    else if one.values.all (·.direct) then { type, known := made, free := true, title := "value" }
    else
      let atLengths (value : Voiced) : Phrase :=
        if value.direct && !plain value.type then
          ascribed value.sized (one.here.valueType value.type).text
        else value.sized
      let known := structured one.here (one.scope.map (.term <| atLengths ·)) type value
      if one.isOwn then { type, known := .ofSized known.phrase type, free := true, title := own }
      else { type, known, free := false, title := "value" }
  | some (.call type slot static _) =>
    { type, known := .term (one.called slot static), free := true, title := own }
  | none => default

/-- **The fact of the step at what is in scope.** Lean finds a value at its lengths in what the step
before gives. A function is given, and a variable, which has its lengths where the fact is of what
is put together or taken apart. -/
def term (one : SpokenStep) : String :=
  let shared := one.isShared
  let told := one.action.isNone
  let given := one.values.map fun value =>
    match value.name with
    | some _ => (if one.isStructure then value.sized else value.known.phrase).argument
    | none =>
      if shared || one.isStructure || !value.free || plain value.type then "_"
      else (ascribed value.known.phrase (functionType .meant value.type).text).argument
  let title := s!"{one.protocol.name}.{if shared then "step" else "known"}{
    "_".intercalate (one.path.map toString)}"
  " ".intercalate ([title] ++ (if shared then ["I"] else []) ++ (if told then ["_"] else []) ++
    one.said.given ++ given ++ if given.isEmpty then [] else ["rfl"])

/-! ## The facts -/

/-- What the fact reads, each value as it is known there; at its lengths where `sized` is set. -/
def reads (one : SpokenStep) (sized : Bool) : List Read :=
  ((renumbered (one.values.map (·.title))).zip one.values).map fun (name, value) =>
    { name, type := value.type, free := !sized && value.free && !plain value.type }

/-- Whether a role makes something of what everyone holds, by putting values together or taking one
apart. The fact says that without its lengths. -/
def isLoosened (one : SpokenStep) (type : Ty) : Bool :=
  one.isOwn && !plain type && one.values.any (!·.direct)

/-- What a step gives that puts values together or takes one apart, where its fact reads them at
their lengths. The fact says the type of it, so a list does not. -/
def structureValue (one : SpokenStep) (type : Ty) (value : Expression) : Phrase :=
  let given := expression one.said.here ((one.reads true).map fun one => .term (word one.name))
    (alone one.positions value)
  match value with
  | .sequence (_ :: _ :: _) => given.sized type
  | _ => given.phrase

/-- The assumptions that the fact has no use of. -/
def unread (one : SpokenStep) : List Assumption :=
  match one.action with
  | some (.compute type value) =>
    if !one.isStructure then [] else if one.isLoosened type then
      -- What stands past the end of a sequence is the zero of each type.
      .declared :: Assumption.classedBut (Algebra.classesOfZero algebra.letters) ++ [.lawful]
    else Assumption.ofMeaning (one.structureValue type value).text
  | _ => []

/-- The fact of a step that puts values together or takes one apart, at their lengths: what it
states and the proof. -/
def structureFact (one : SpokenStep) (action : Action) (type : Ty) (value : Expression)
    (proof : String) : List String × String :=
  let said := one.said
  let result := one.structureValue type value
  if one.isLoosened type then
    let result := ofType (unsized result type).text (functionType .meant type).text
    (said.actionMeans one.protocol action type (sized result type).argument,
      s!"loosened (past I) (shape := {(shape type).text}) (type := {
        (said.inside.ground type).text}) {(fits type).argument} ({proof})")
  else (said.actionMeans one.protocol action type result.argument, proof)

/-- The name of its fact. -/
def title (one : SpokenStep) : String :=
  s!"{one.protocol.name}.known{"_".intercalate (one.path.map toString)}"

/-- The fact of the step. -/
def fact (one : SpokenStep) : Declaration :=
  let protocol := one.protocol
  let said := one.said
  let spot := s!"At place {".".intercalate (one.path.map toString)} of `{protocol.name}`"
  let title := one.title
  let positions := one.positions
  let stated (words binders : String) (reads : List Read) (statement : List String)
      (proof : String) : Declaration :=
    leavingOut one.unread ++ [doc s!"{spot} {words}", s!"theorem {title}{binders}{said.binders}{
        String.join (reads.map (·.binder said.here))}"] ++
      readingPremise said.here positions (reads.map fun one => (one.sized.argument, one.type)) ++
      statement ++ said.provedOf positions (reads.map (·.name)) proof
  let reads := one.reads false
  let value (made : Function) (static : List Size) : Phrase :=
    apply (made.atTypes .meant) (static.map said.here.size ++ reads.map (·.unsized))
  match one.step with
  | .shared action | .own _ action =>
    match action with
    | .compute type value =>
      match structureProof value with
      | some proof =>
        let (statement, proof) := one.structureFact action type value proof
        stated "a role computes a value." "" (one.reads true) statement proof
      | none =>
        let made := expression said.here (reads.map (.term ·.unsized)) (alone positions value)
        stated "a role computes a value." "" reads
          (said.actionMeans protocol action type
            (ofType (atBounds type (made.sized type)).text
              (said.here.valueType type).text).argument)
          (said.codeGives protocol (reads.map (·.type)) type value (readAs positions reads))
    | .call type slot static _ =>
      match protocol.function one.text slot with
      | none => [nothing.text]
      | some made => stated s!"a role calls `{made.name}`." "" reads
          (said.actionMeans protocol action type (sized (value made static) type).argument)
          (said.slotGives protocol made slot static (readAs positions reads))
  | .tell slot static _ =>
    match protocol.function one.text slot with
    | none => [nothing.text]
    | some made => stated "the check passes just where the function is true."
        " (known : Known I)" reads
        (said.checkMeans protocol slot static positions (value made static))
        (said.slotPasses protocol made slot static (readAs positions reads))
  | _ => []

end SpokenStep

end

end Quod.Cli.Rules
