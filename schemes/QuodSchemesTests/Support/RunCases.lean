module

public meta import Demonstrandum.Semantics.Function
public meta import Demonstrandum.Statement.Registry
public meta import Quod.Codec.Deployment
public meta import Quod.Codec.Digest
public meta import Quod.Codec.Resolved
public meta import Quod.Datum.Check.Total

/-!
# A run as a case of the native interpreter

A run of code in hand, written as lines of text from which the tests in `erat/` run the same code
again. A case holds what the run is given and what it is answered, so the native interpreter needs
nothing else; and it holds what the run asked and how it ended, which the tests compare.

A **deployment** says which units a program takes its functions and its hashes from. It is uses of
units (`Quod.Datum.UnitUse`), each with a key, a unit at a version, arguments and what answers what
the unit leaves open, here the name of a hash. An operation of a unit whose use names the hash is
answered by it at the input that the rule below makes. Every other operation is answered by a value
that is chosen by a number, which the case holds.

**The rule** (`input`) makes the bytes that a hash is asked at from an operation: the frame of a
tag that says whose operation it is, the static naturals and types, the length of the reply, and
the frame of the format of each argument. Only an operation over data has an input, and only one
whose reply is bytes.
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

/-- What a case has of a deployment: the capacity of a block of coins, and each use with what its
unit declares there. -/
structure Deployed where
  capacity : Nat
  uses : List (UnitUse × Vocabulary)

/-- Uses of units at the records of the units and a capacity. An error where a unit has no record,
or does not take its use. -/
def deployed (records : List UnitRecord) (capacity : Nat) (uses : List UnitUse) :
    Except String Deployed := do
  let placed ← uses.mapM fun use =>
    match (UnitRecord.find? records use.unit).bind (·.declares use.key use.arguments capacity) with
    | some unit => .ok (use, unit.owned)
    | none => .error s!"no unit takes the use {keyName use.key}"
  return ⟨capacity, placed⟩

/-- The uses of a deployment that closes. An error where the choices do not close at the records of
the units and the capacity. -/
def closed (records : List UnitRecord) (capacity : Nat) (choices : DeploymentChoices) :
    Except String Deployed :=
  if (choices.close records capacity).isSome then deployed records capacity choices.all
  else .error "the choices of a deployment do not close"

/-- The one hash by its name: SHA-256 with a counter (`expand`). -/
def sha : Implementation := .named key% "sha2-256.mgf1"

/-- As many bytes as asked from an input: the SHA-256 of the input and a counter of four bytes,
the high byte first, for each block of 32 bytes. -/
def expand (input : List UInt8) (count : Nat) : List UInt8 :=
  ((List.range ((count + 31) / 32)).flatMap fun block =>
    sha256 (input ++
      [24, 16, 8, 0].map fun shift => ((block >>> shift) % 256).toUInt8)).take count

/-- **The tag** of an operation: the key of the use that serves it, the unit with its version, the
arguments of the use, and the key of the operation. None where no use that names the hash has it. -/
def tag (deployment : Deployed) (key : OperationKey) : Option (List UInt8) := do
  let (use, _) ← deployment.uses.find? fun (use, declared) =>
    use.implementations == [sha] && declared.operations.any (·.key == key)
  pure (use.key.write ++ use.unit.write ++ writeList writeNatural use.arguments ++ key.write)

/-! ## The rule -/

/-- The canonical bytes of a ground type: the tag that `Ty.write` gives it, then its parts. The
items of a sequence are written position by position, since a ground type is its items. -/
def groundWrite : GroundTy → List UInt8
  | .bool => [0]
  | .nat => [1]
  | .bounded bound => 2 :: writeNatural bound
  | .bytes => [3]
  | .primitive key => 4 :: key.write
  | .sequence length item =>
    5 :: writeNatural length ++
      (List.ofFn fun position => groundWrite (item position)).flatten
  | .tuple items => 6 :: writeNatural items.length ++ writeAll items
  | .variant cases => 7 :: writeNatural cases.length ++ writeAll cases
  | .handle kind naturals types =>
    9 :: kind.write ++ writeList writeNatural naturals ++ writeNatural types.length ++
      writeAll types
termination_by structural type => type
where
  writeAll : List GroundTy → List UInt8
    | [] => []
    | type :: rest => groundWrite type ++ writeAll rest
  termination_by structural types => types

/-- The number of bytes that a value of nested sequences of bytes holds; none at another type. -/
def byteCount : GroundTy → Option Nat
  | .bounded 256 => some 1
  | .sequence length item =>
    (List.ofFn fun position : Fin length => byteCount (item position)).foldl
      (fun total here => do pure ((← total) + (← here))) (some 0)
  | _ => none

/-- A value of nested sequences of bytes, filled from its bytes in order. -/
def filled {carrier : Carriers} : GroundTy → List UInt8 → Option (Val carrier × List UInt8)
  | .bounded 256, byte :: rest => some (.nat byte.toNat, rest)
  | .sequence length item, bytes =>
    ((List.ofFn fun position : Fin length =>
      filled (carrier := carrier) (item position)).foldl
        (fun state next => do
          let (done, left) ← state
          let (value, after) ← next left
          pure (done.push value, after)) (some (#[], bytes))).map
      fun (values, left) => (.sequence values, left)
  | _, _ => none

/-- Whether a ground type holds no handle. A handle has no bytes, so an operation that takes one
has no input. -/
def isData : GroundTy → Bool
  | .bool | .nat | .bounded _ | .bytes | .primitive _ => true
  | .sequence _ item => (List.ofFn fun position => isData (item position)).all id
  | .tuple items | .variant items => allData items
  | .handle .. => false
termination_by structural type => type
where
  allData : List GroundTy → Bool
    | [] => true
    | type :: rest => isData type && allData rest
  termination_by structural types => types

section Run

variable {v : Vocabulary} (I : Interpretation v)

/-- The bytes of the arguments of an operation, each framed. -/
def writeArguments : (types : List GroundTy) → ElAll I.carrier types → List UInt8
  | [], _ => []
  | type :: rest, (first, others) =>
    writeBytes (writeValue I.formats 0 type first) ++ writeArguments rest others

def parameterTypes (operation : Operation I) : List GroundTy :=
  Ty.evalAll operation.statics.naturals operation.statics.families []
    operation.declaration.parameters

/-- The static values of an operation. -/
def writeStatics (operation : Operation I) : List UInt8 :=
  writeList writeNatural operation.naturals ++ writeList groundWrite operation.types

/-- **The rule**: the bytes that a hash is asked at. -/
def input (tag : List UInt8) (operation : Operation I) : Option (List UInt8) := do
  let count ← byteCount operation.reply
  if !isData.allData (parameterTypes I operation) then none
  pure (writeBytes tag ++ writeStatics I operation ++ writeNatural count ++
    writeArguments I _ operation.arguments)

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
and answered. None where the operation takes what is no data, or a hash has no input for it. -/
def answer (deployment : Deployed) (number : Nat) (operation : Operation I) :
    Option (El I.carrier operation.reply × String) := do
  if !isData.allData (parameterTypes I operation) then none
  let key := operation.declaration.key
  let question := brief (writeStatics I operation ++ writeArguments I _ operation.arguments)
  match tag deployment key with
  | some tag =>
    let input ← input I tag operation
    let output := expand input (← byteCount operation.reply)
    let (value, _) ← filled operation.reply output
    let typed ← decode I.carrier operation.reply value
    pure (typed, s!"hashed {operationName key} {question} {brief input} {hex output}")
  | none =>
    let typed ← decode I.carrier operation.reply (chosen I.ranks (number + 3) operation.reply)
    pure (typed,
      s!"asked {operationName key} {question} {hex (writeValue I.formats 0 _ typed)}")

/-- How a run ends: as the interpreter says, or with no answer. -/
inductive Outcome (α : Type) where
  | ended (result : Except Ending α)
  | unanswered

/-- The run of a process in the world of a deployment, with the lines of what was asked. -/
def runIn (deployment : Deployed) {α : Type} (process : Process I α) :
    Outcome α × List String :=
  OracleComp.construct (C := fun _ => List String → Outcome α × List String)
    (fun value asked => (.ended (.ok value), asked.reverse))
    (fun node _ after asked =>
      match node, after with
      | .inl operation, after =>
        match answer I deployment asked.length operation with
        | some (reply, line) => after reply (line :: asked)
        | none => (.unanswered, asked.reverse)
      | .inr which, _ => (.ended (.error which), asked.reverse)) process []

/-! ## The lines of a case -/

/-- A program with its name in the file. -/
structure Program where
  name : String
  code : Resolved

/-- The line of a deployment and of each use, with what its unit declares there itself. -/
def deploymentLines (name : String) (deployment : Deployed) : List String :=
  s!"deployment {name} {deployment.capacity}" :: deployment.uses.map fun (use, declared) =>
    s!"use {keyName use.key} {keyName use.unit.key} {use.unit.version} " ++
      s!"{commas (use.arguments.map toString)} " ++
      s!"{commas (use.implementations.map fun (.named name) => keyName name)} {hex declared.write}"

def programLines (program : Program) : List String :=
  [s!"program {program.name}", s!"bytes {hex (Bytes.encode Resolved.write program.code)}",
    s!"digest {program.code.digest.hex}"]

/-- The types of the parameters and of the result of a program, at its naturals. -/
def groundTypes (program : Program) (naturals : List Nat) : List GroundTy × GroundTy :=
  match program.code with
  | .mk code own families .. =>
    let ground := fun type : Ty => type.eval (naturals.drop own)
      (families.map (Ty.family (naturals.take own) [] [])) []
    (code.signature.parameters.map ground, ground code.signature.result)

/-- The value that a run of a program returns, if it returns one, and the lines of the case. An
error where the program is not checked code and nothing says so, where an argument is no value of
its type, and where the run is a fault or the world has no answer: of such a run the two sides are
not to agree. -/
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
  let (outcome, asked) := runIn I deployment (meaning I program.code naturals arguments)
  let (value, last) ← match outcome with
    | .ended (.ok value) => match decode I.carrier result value with
      | some typed => .ok (some value, s!"returned {hex (writeValue I.formats 0 _ typed)}")
      | none => .error s!"{name}: the result is no value of its type"
    | .ended (.error .reject) => .ok (none, "rejected")
    | .ended (.error .stop) => .ok (none, "stopped")
    | .ended (.error .fault) => .error s!"{name}: a fault"
    | .unanswered => .error s!"{name}: an operation has no answer"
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
