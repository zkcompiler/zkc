module

public meta import Demonstrandum.Semantics.Spec.Eval
public meta import Demonstrandum.Statement.Rule.Answer
public meta import Quod.Codec.Deployment
public meta import Quod.Codec.Digest
public meta import Quod.Codec.Resolved
public meta import Quod.Datum.Check.Code

/-!
# A run as a case of the native interpreter

A run of code in hand, written as lines of text from which the tests in `erat/` run the same code
again. A case holds what the run is given and what it is answered, so the native interpreter needs
nothing else; and it holds what the run asked and how it ended, which the tests compare.

A **deployment** says which units a program takes its functions and its hashes from. It is uses of
units (`Quod.Datum.UnitUse`), each with a key, a unit at a version, arguments and what answers what
the unit leaves open, here the name of a hash. An operation of a unit whose use names a hash has the
answer of that hash (`Demonstrandum.HashRule.answer`). Every other operation is answered by a value
that is chosen by a number, which the case holds. Where hashes answer all that a run asks, it is the
run at the functions that the uses name (`Demonstrandum.HashRule.answers`), and nothing is written
where the two end in two ways.

The modules that say the runs share the small programs that stand here: some statements over a
vocabulary (`programOver`), and one function of it on the arguments of the program (`functionOver`).
-/

namespace QuodSchemesTests.Support.RunCases

open Demonstrandum Quod.Datum Quod.Datum.Bytes OracleSpec OracleComp

public meta section

/-! ## Text -/

def hex (bytes : List UInt8) : String :=
  if bytes.isEmpty then "-" else Bytes.hex ⟨bytes.toArray⟩

def sha256 (bytes : List UInt8) : List UInt8 := (Sha256.hash ⟨bytes.toArray⟩).data.toList

/-- Bytes by their number and the first eight bytes of their SHA-256. -/
def brief (bytes : List UInt8) : String := s!"{bytes.length}:{hex ((sha256 bytes).take 8)}"

def keyName (key : Key) : String := (key.name?).getD "?"

def operationName : OperationKey → String
  | .declared key => keyName key
  | .ofKind kind action => keyName kind ++ "." ++ match action with
    | .send => "send" | .receive => "receive" | .query => "query"

/-- Words with a comma between two. -/
def commas (words : List String) : String :=
  if words.isEmpty then "-" else String.intercalate "," words

/-! ## A deployment -/

/-- What a case has of a deployment: the kinds that its commitments serve, and each use with what
its unit declares there. -/
structure Deployed where
  kinds : List KindDecl
  uses : List (UnitUse × UnitData)

/-- The uses with what each declares itself. -/
def Deployed.owned (deployment : Deployed) : List (UnitUse × Vocabulary) :=
  deployment.uses.map fun (use, declared) => (use, declared.owned)

/-- One use of a unit that no record says. It declares what a vocabulary has, under the key of the
use and over nothing else, and the kinds of the vocabulary stand beside it. -/
def Deployed.one (use : UnitUse) (vocabulary : Vocabulary) : Deployed :=
  let own := { vocabulary with kinds := [] }
  ⟨vocabulary.kinds, [(use, ⟨⟨use.key, 1⟩, own, own⟩)]⟩

/-- Uses of units at the records of the units and a capacity, beside some kinds. An error where a
unit has no record, or does not take its use. -/
def deployed (records : List UnitRecord) (capacity : Nat) (kinds : List KindDecl)
    (uses : List UnitUse) : Except String Deployed := do
  let placed ← uses.mapM fun use =>
    match (UnitRecord.find? records use.unit).bind (·.declares use.key use.arguments capacity) with
    | some unit => .ok (use, unit)
    | none => .error s!"no unit takes the use {keyName use.key}"
  return ⟨kinds, placed⟩

/-- The uses of a deployment that closes. An error where the choices do not close at the records of
the units and the capacity. -/
def closed (records : List UnitRecord) (capacity : Nat) (choices : DeploymentChoices) :
    Except String Deployed :=
  if (choices.close records capacity).isSome then
    deployed records capacity choices.kinds choices.all
  else .error "the choices of a deployment do not close"

/-- The one hash that is known, by its name (`Demonstrandum.HashRule.named`). -/
def sha : Implementation := .named key% "sha2-256.mgf1"

section Run

variable {v : Vocabulary} (I : Interpretation v)

/-! ## The world of a run -/

/-- Some value of a type of data, chosen by a number: the answer of an operation that no hash
computes. Of a primitive type it is a value whose rank is of any length that the ranks have. -/
def chosen {carrier : Carriers} (ranks : Ranks carrier) (seed : Nat) : GroundTy → Val carrier
  | .bool => .bool (seed % 2 == 1)
  | .nat => .nat (seed * 131)
  | .bounded bound => .nat ((seed * 7) % bound)
  | .bytes => .bytes
    ⟨((List.range (seed % 5)).map fun place => (seed * (place + 3)).toUInt8).toArray⟩
  | .primitive key => match ranks key with
    | some ranked =>
      if some : 0 < ranked.size then
        .primitive key (ranked.value ⟨(seed + 2) ^ 200 % ranked.size, Nat.mod_lt _ some⟩)
      else .tuple []
    | none => .tuple []
  | .sequence _ item =>
    .sequence (List.ofFn fun position =>
      chosen ranks (seed + position.val + 1) (item position)).toArray
  | .tuple items => .tuple (chosenAll seed items)
  | .variant cases => pick seed (seed % cases.length) 0 cases
  | _ => .tuple []
termination_by structural type => type
where
  chosenAll (seed : Nat) : List GroundTy → List (Val carrier)
    | [] => []
    | type :: rest => chosen ranks (seed + 1) type :: chosenAll (seed + 1) rest
  termination_by structural types => types
  pick (seed wanted here : Nat) : List GroundTy → Val carrier
    | [] => .tuple []
    | type :: rest =>
      if here == wanted then .inject here (chosen ranks (seed + 2) type)
      else pick seed wanted (here + 1) rest
  termination_by structural types => types

/-- The answer of the world to an operation, and the line of the case that says what was asked
and answered: the hash's where the unit's use names one. None where the operation takes what is no
data, or where the hash has no answer for it. -/
def answer (deployment : Deployed) (number : Nat) (operation : Operation I) :
    Option (El I.carrier operation.reply × String) := do
  if !GroundTy.isDataAll (HashRule.parameterTypes I operation) then none
  let key := operation.declaration.key
  let arguments :=
    HashRule.argumentStrings I (HashRule.parameterTypes I operation) operation.arguments
  let question := brief (HashRule.staticsWrite I operation ++ arguments.flatMap writeBytes)
  match (HashRule.owner deployment.owned key).filter (!·.implementations.isEmpty) with
  | some use =>
    let input ← HashRule.input I use operation
    let output ← HashRule.output I use operation
    let typed ← HashRule.answer I use operation
    pure (typed, s!"hashed {operationName key} {question} {brief input} {hex output}")
  | none =>
    let typed ← decode I.carrier operation.reply (chosen I.ranks (number + 3) operation.reply)
    pure (typed,
      s!"asked {operationName key} {question} {hex (writeValue I.formats 0 _ typed)}")

/-- The world of a deployment. Its state is the lines of what was asked, the last first, and the
number of an answer is how many were asked before. -/
def world (deployment : Deployed) : QueryImpl (operations I) (StateT (List String) Option) :=
  ⟨fun operation => StateT.mk fun asked =>
    (answer I deployment asked.length operation).map fun (reply, line) => (reply, line :: asked)⟩

/-- The run of a process in the world of a deployment: how it ends, with the lines of what was
asked. None where an operation has no answer. -/
def runIn (deployment : Deployed) {α : Type} (process : Process I α) :
    Option (Except Ending α × List String) :=
  ((simulateQ (withExits (world I deployment)) process).run.run []).map fun (ended, asked) =>
    (ended, asked.reverse)

/-! ## Small programs -/

/-- A program over a vocabulary with nothing bound, whose result is its last statement's. It may ask
the operations that are given. -/
def programOver (vocabulary : Vocabulary) (parameters : List Ty) (result : Ty)
    (statements : List Statement) (asks : List OperationKey := []) : Resolved :=
  let code : Def := {
    vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, parameters, result, ⟨asks, []⟩⟩
    body := .mk statements 0 }
  .mk code 0 [] [] [] []

/-- A function of a vocabulary or of the core at static values, on the arguments of the program. -/
def functionOver (vocabulary : Vocabulary) (declaration : FunctionDecl) (naturals : List Nat)
    (families : List Ty) : Resolved :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, families⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let result := written declaration.result
  programOver vocabulary parameters result [.compute result
    (.function declaration.key statics (List.range parameters.length).reverse)]

/-- The value of a type that some bytes are. An error where they are none, or more than one. -/
def valueAt (type : Ty) (bytes : List UInt8) : Except String (Val I.carrier) :=
  match readValue I.formats 0 (type.eval [] [] []) bytes with
  | some (typed, []) => .ok (encode I.carrier _ typed)
  | _ => .error s!"no value: {brief bytes}"

/-! ## The lines of a case -/

/-- A program with its name in the file. -/
structure Program where
  name : String
  code : Resolved

/-- The line of a use: its key, its unit with the version, its arguments, and the names of the
functions that it gives. -/
def useLine (use : UnitUse) : String :=
  s!"use {keyName use.key} {keyName use.unit.key} {use.unit.version} " ++
    s!"{commas (use.arguments.map toString)} " ++
    commas (use.implementations.map fun (.named name) => keyName name)

/-- The line of a deployment and of each use, with what its unit declares there itself. -/
def deploymentLines (name : String) (deployment : Deployed) : List String :=
  let uses := deployment.uses.map fun (use, declared) =>
    s!"{useLine use} {hex declared.owned.write}"
  s!"deployment {name}" :: uses ++ deployment.kinds.map (s!"kind {hex ·.write}")

def programLines (program : Program) : List String :=
  [s!"program {program.name}", s!"bytes {hex (Bytes.encode Resolved.write program.code)}",
    s!"digest {program.code.digestNumber.hex}"]

/-- The types of the parameters and of the result of a program, at its naturals. -/
def groundTypes (program : Program) (naturals : List Nat) : List GroundTy × GroundTy :=
  match program.code with
  | .mk code own families .. =>
    let ground := fun type : Ty => type.eval (naturals.drop own)
      (families.map (Ty.family (naturals.take own) [] [])) []
    (code.signature.parameters.map ground, ground code.signature.result)

/-- The value that a run of a program returns, if it returns one, and the line that says how the run
ends. An error where the value has another type, and where the run is a fault: of such a run the two
sides are not to agree. -/
def ending (name : String) (result : GroundTy) :
    Except Ending (Val I.carrier) → Except String (Option (Val I.carrier) × String)
  | .ok value => match decode I.carrier result value with
    | some typed => .ok (some value, s!"returned {hex (writeValue I.formats 0 _ typed)}")
    | none => .error s!"{name}: the result is no value of its type"
  | .error .reject => .ok (none, "rejected")
  | .error .stop => .ok (none, "stopped")
  | .error .fault => .error s!"{name}: a fault"

/-- The value that a run of a program returns, if it returns one, and the lines of the case. An
error where the program is not checked code and nothing says so, where an argument is no value of
its type, where an operation has no answer, where the run has no ending that a case has, and where
hashes answer all that is asked and the run at the functions of the uses has another ending. -/
def runLines (deployment : Deployed) (program : Program) (name : String) (naturals : List Nat)
    (arguments : List (Val I.carrier)) (checked : Bool := true) :
    Except String (Option (Val I.carrier) × List String) := do
  unless program.code.checked v false == checked do
    throw s!"{program.name}: whether it is checked code is not what is said"
  let (parameters, result) := groundTypes program naturals
  unless parameters.length == arguments.length do
    throw s!"{name}: another number of arguments"
  let given ← (parameters.zip arguments).mapM fun (type, value) =>
    match decode I.carrier type value with
    | some typed => .ok s!"argument {hex (writeValue I.formats 0 type typed)}"
    | none => .error s!"{name}: an argument is no value of its type"
  let process := meaning I program.code naturals arguments
  let some (ended, asked) := runIn I deployment process
    | throw s!"{name}: an operation has no answer"
  let (value, last) ← ending I name result ended
  if asked.all (·.startsWith "hashed ") then
    let some alone := process.answered (HashRule.answers I deployment.owned)
      | throw s!"{name}: the functions of the uses have no answer"
    unless (← ending I name result alone).2 == last do
      throw s!"{name}: at the functions of the uses it ends in another way"
  let given := s!"naturals {commas (naturals.map toString)}" :: given
  return (value, s!"run {name}" :: given ++ asked ++ [last])

/-- A program with the runs that are made of it, each the naturals and the arguments. -/
structure Runs where
  name : String
  code : Resolved
  inputs : List (List Nat × List (Val I.carrier))

/-- The lines of a program and of its runs, which are named by their numbers. -/
def Runs.lines (deployment : Deployed) (runs : Runs I) (checked : Bool := true) :
    Except String (List String) := do
  let program : Program := ⟨runs.name, runs.code⟩
  let cases ← runs.inputs.zipIdx.mapM fun ((naturals, arguments), place) => do
    let name := s!"{runs.name}.{place}"
    return (← runLines I deployment program name naturals arguments checked).2
  return programLines program ++ cases.flatten

end Run

end

end QuodSchemesTests.Support.RunCases
