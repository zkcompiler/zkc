module

public meta import QuodSchemes.EqualRatioLine.Instance
public meta import QuodSchemesTests.EqualRatioLine.Runs
public meta import QuodSchemesTests.Support.RunFunctions
public meta import QuodSchemesTests.Support.RunSchemes

/-!
# Programs over a field as cases of the native interpreter

The arithmetic unit at the integers modulo a number: its functions, the functions of the core at the
unit's type and at types that hold it, and a sample. Then the prover and the verifier of equal ratio
over the line, at the two widths of a slot that the scheme is run at in Lean. Each is run in the
model that the library's catalogue means by the deployment (`QuodSchemes.EqualRatioLine.meant`). The
functions of the second version of the unit are run in the model that the catalogue means by a
deployment with that version beside a line.

The numbers are the two primes of the tests, of 31 bits and of 255; three small primes: two, whose
coin is from one byte, and three and 257 in more bytes than their elements need, so that a padded
format is read and written; and four that are no primes, since the unit takes any number: six, where
a product of two elements that are not zero may be zero; 256 in one byte, where every byte is an
element; one, whose one element is written in no bytes; and `2 ^ 65 + 6`, whose elements are longer
than a machine's word.
-/

namespace QuodSchemesTests.Support.RunFields

open Demonstrandum Quod.Datum Quod.Datum.Bytes
open QuodSchemesTests.Support.RunCases
open QuodSchemesTests.Support.RunFunctions (alone)
open QuodSchemesTests.Support.RunSchemes (Tried proveAndVerify schemeLines)
open QuodLibrary.Arithmetic (Takes carrier field)
open QuodLibraryTests.Primes (large small)
open QuodSchemes.EqualRatioLine (deployedAssembly vocabulary proverCode verifierCode Decided)
open QuodSchemesTests.EqualRatioLine (narrow wide)

public meta section

/-! ## The deployment -/

/-- The units of equal ratio over the line, at a modulus in a number of bytes and a width of a slot:
those of the deployment that the scheme chooses there, closed. -/
def units (modulus bytes width : Nat) : Except String Deployed :=
  closed QuodLibrary.catalogue.records 1 (QuodSchemes.EqualRatioLine.choices width modulus bytes)

/-- The interpretation of the model that the deployment means. -/
abbrev Means {width modulus bytes : Nat} [NeZero modulus] (takes : Takes modulus bytes)
    (decided : Decided width) : Interpretation (vocabulary width) :=
  (deployedAssembly takes decided).library.interpretation

section Functions

variable {modulus bytes : Nat} [NeZero modulus] (takes : Takes modulus bytes)

/-- The interpretation that the functions are run in. The width of a slot is not in them. -/
abbrev At : Interpretation (vocabulary 8) := Means takes narrow

abbrev Value := Val (carrier (ZMod modulus))

/-- The element that a natural is. -/
def element (value : Nat) : Value (modulus := modulus) :=
  .primitive key% "field" (value : ZMod modulus)

/-- A program over the arithmetic unit whose result is its last statement's. -/
def program (parameters : List Ty) (result : Ty) (statements : List Statement)
    (asks : List OperationKey := []) : Resolved :=
  alone {
    vocabulary := QuodLibrary.Arithmetic.vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, parameters, result, ⟨asks, []⟩⟩
    body := .mk statements 0 }

/-- A function at families of types, on the arguments of the program. -/
def called (name : String) (declaration : FunctionDecl) (naturals : List Nat) (families : List Ty)
    (arguments : List (List (Value (modulus := modulus)))) : Runs (At takes) :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, families⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let result := written declaration.result
  ⟨s!"field.{name}", program parameters result [.compute result
      (.function declaration.key statics (List.range parameters.length).reverse)],
    arguments.map (([], ·))⟩

/-- A sample of a type. -/
def sampled (name : String) (type : Ty) : Runs (At takes) :=
  ⟨s!"field.sample.{name}", program [] type [.op type Core.sample.key ⟨[], [type]⟩ []]
    [Core.sample.key], [([], [])]⟩

/-- Elements at both ends of the residues and between. -/
def elements : List Nat :=
  [0, 1, 2, modulus / 2, modulus / 2 + 1, modulus - 2, modulus - 1].eraseDups

/-- Types that hold an element, with a value of each. -/
def shapes : List (String × Ty × Value (modulus := modulus)) := [
  ("element", field, element (modulus - 1)),
  ("row", .sequence field (.literal 3),
    .sequence #[element 1, element (modulus / 2), element (modulus - 1)]),
  ("tuple", .tuple [.nat, field, .bool], .tuple [.nat 300, element (modulus - 1), .bool true]),
  ("variant", .variant [.tuple [], field], .inject 1 (element (modulus / 2)))]

/-- What the reader of a format is given for a value: its bytes, whole, with more after them, and at
some sixteen places cut and with a bit of the byte turned. -/
def readings (type : Ty) (value : Value (modulus := modulus)) : List (List UInt8) :=
  match decode (carrier (ZMod modulus)) (type.eval [] [] []) value with
  | none => []
  | some typed =>
    let written := writeValue (At takes).formats 0 _ typed
    let places := (List.range written.length).filter (· % (written.length / 16 + 1) == 0)
    [written, written ++ [9, 8]] ++ places.map written.take ++
      places.flatMap fun place => [1, 0x80].map fun mask => written.modify place (· ^^^ mask)

def functions : List (Runs (At takes)) :=
  let raw := QuodLibrary.Arithmetic.naturalBytes bytes
  let given := fun raw : List UInt8 => [(Val.bytes ⟨raw.toArray⟩ : Value (modulus := modulus))]
  let pairs := (elements (modulus := modulus)).flatMap fun left =>
    (elements (modulus := modulus)).map fun right => [element left, element right]
  let least := (List.range 100).find? (reduces · modulus) |>.getD 0
  let strings := [0, least - 1, least, least + 1].flatMap fun length =>
    [List.replicate length 255, (List.range length).map fun place => (place * 37 + 1).toUInt8,
      raw modulus ++ List.replicate (length - bytes) 0]
  let others := [modulus, modulus + 1, 256 ^ bytes - 1].map raw
  [called takes "add" (QuodLibrary.Arithmetic.function key% "field.add" [field, field] field)
      [] [] pairs,
    called takes "mul" (QuodLibrary.Arithmetic.function key% "field.mul" [field, field] field)
      [] [] pairs,
    called takes "eq" Core.dataEq [] [field] pairs,
    called takes "coin" Core.coinDecode [] [field] (strings.map given),
    called takes "read" Core.formatRead [0] [field] (others.map given),
    sampled takes "element" field,
    sampled takes "mixed" (.tuple [field, .bool, .sequence field (.literal 2),
      .bounded (.literal 5)])] ++
  shapes.flatMap fun (name, type, value) => [
    called takes s!"eq.{name}" Core.dataEq [] [type] [[value, value]],
    called takes s!"write.{name}" Core.formatWrite [0] [type] [[value]],
    called takes s!"read.{name}" Core.formatRead [0] [type]
      ((readings takes type value).map given)]

/-- The lines of the functions modulo a number, which has a name in the file. -/
def functionLines (name : String) : Except String (List String) := do
  let deployment ← units modulus bytes 8
  let lines ← (functions takes).mapM (·.lines (At takes) deployment)
  return deploymentLines s!"field-{name}" deployment ++ lines.flatten

end Functions

/-! ## The second version of the arithmetic -/

section Version2

variable {v : Vocabulary} (I : Interpretation v) (modulus bytes : Nat)

/-- The use of the second version at a modulus and the bytes of an element. -/
def secondUse : UnitUse :=
  ⟨key% "arithmetic", QuodLibrary.Arithmetic.Version2.record.name, [modulus, bytes], []⟩

/-- A line with that use beside it. -/
def secondChoices : DeploymentChoices :=
  ⟨0, .line [6] ⟨key% "line", QuodLibrary.Transport.record.name, [8], [sha]⟩, [],
    [secondUse modulus bytes]⟩

/-- The element at a rank, as the reader of a format gives it. An error where there is none. -/
def ranked (rank : Nat) : Except String (Val I.carrier) :=
  match readValue I.formats 0 (field.eval [] [] [])
      (QuodLibrary.Arithmetic.naturalBytes bytes rank) with
  | some (typed, []) => .ok (encode I.carrier _ typed)
  | _ => .error s!"no element is at the rank {rank}"

/-- A program that computes a function of the unit on its parameters. -/
def calledSecond (declaration : FunctionDecl) (arguments : List (List (Val I.carrier))) : Runs I :=
  ⟨s!"second.{keyName declaration.key}", alone {
    vocabulary := QuodLibrary.Arithmetic.Version2.vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, declaration.parameters, declaration.result, ⟨[], []⟩⟩
    body := .mk [.compute declaration.result (.function declaration.key ⟨[], []⟩
      (List.range declaration.parameters.length).reverse)] 0 },
    arguments.map (([], ·))⟩

/-- Naturals whose elements are taken: those beside the modulus, a multiple of it with one more, and
some that are longer than an element and than a machine's word. -/
def naturals : List Nat :=
  [0, 1, 2, modulus - 1, modulus, modulus + 1, 5 * modulus + 1, 2 ^ 32 + 3, 2 ^ 64, 2 ^ 70 + 5,
    modulus ^ 3 + modulus / 2].eraseDups

/-- The lines of each function of the unit: of `field.of` at the naturals above, and of the others
at each two of up to four elements, in both orders. -/
def secondLines (name : String) : Except String (List String) := do
  let choices := secondChoices modulus bytes
  let deployment ← closed QuodLibrary.records 1 choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices 1 | throw s!"{name}: no meaning"
  let I := a.model.interpretation
  let ranks := [0, 1, modulus / 2 + 1, modulus - 1].filter (· < modulus)
  let elements ← ranks.eraseDups.mapM (ranked I bytes)
  let pairs := elements.flatMap fun left => elements.map fun right => [left, right]
  let lines ← QuodLibrary.Arithmetic.Version2.vocabulary.functions.mapM fun declaration =>
    let arguments := if declaration.parameters == [.nat] then (naturals modulus).map ([.nat ·])
      else pairs
    (calledSecond I declaration arguments).lines I deployment
  return deploymentLines s!"second-{name}" deployment ++ lines.flatten

end Version2

/-! ## Equal ratio over the line -/

section Scheme

variable {width : Nat} (decided : Decided width) {modulus bytes : Nat} [NeZero modulus]
  (takes : Takes modulus bytes)

/-- The claim `(3, 5, 3 * x, y)` at two numbers. Its witness is the first where the last is five
times it, and it has none otherwise. -/
def claimed (exponent last : Nat) : Value (modulus := modulus) :=
  .tuple [element 3, element 5, element (3 * exponent), element last]

/-- The runs of the prover and of the verifier, in the scheme's name, at a claim
`(3, 5, 3 * x, 5 * x)`, a witness and a number that says the input of the run. The proof is also
tried at a claim that has no witness. -/
def equalRatio (name : String) (deployment : Deployed) (prover verifier : Program)
    (place exponent witness : Nat) : Except String Tried :=
  proveAndVerify (Means takes decided) deployment prover verifier s!"{name}.{place}" []
    [9, place.toUInt8] (claimed exponent (5 * exponent)) (element witness)
    [claimed exponent (5 * exponent + 1)] (each := if width < 32 then 1 else 9)

/-- The lines of the scheme at a width and a field: a run at each witness, and one at a witness of
another claim, whose proof is refused. -/
def schemeRuns (name : String) (witnesses : List Nat) : Except String (List String) := do
  let deployment ← units modulus bytes width
  let prover : Program := ⟨s!"{name}.prover", proverCode width⟩
  let verifier : Program := ⟨s!"{name}.verifier", verifierCode width⟩
  let run := equalRatio decided takes name deployment prover verifier
  schemeLines name deployment prover verifier <|
    witnesses.zipIdx.map (fun (witness, place) => run place witness witness) ++
      [run witnesses.length 7 8]

end Scheme

/-! ## The cases -/

/-- The unit takes the prime of 31 bits in four bytes. -/
theorem takes_small : Takes small 4 := by decide +kernel

/-- The unit takes the prime of 255 bits in 32 bytes. -/
theorem takes_large : Takes large 32 := by decide +kernel

/-- The unit takes a number of 66 bits that is no prime in nine bytes. -/
theorem takes_composite : Takes (2 ^ 65 + 6) 9 := by decide +kernel

/-- The lines of the file. -/
def lines : Except String (List String) := do
  let functions ← [functionLines (modulus := 2) (bytes := 1) (by decide) "2",
    functionLines (modulus := 3) (bytes := 2) (by decide) "3",
    functionLines (modulus := 6) (bytes := 1) (by decide) "6",
    functionLines (modulus := 256) (bytes := 1) (by decide) "256",
    functionLines (modulus := 257) (bytes := 3) (by decide) "257",
    functionLines takes_small "31-bits", functionLines takes_large "255-bits",
    functionLines (modulus := 1) (bytes := 0) (by decide) "1",
    functionLines takes_composite "66-bits"].mapM id
  let second ← [secondLines 2 1 "2", secondLines 3 2 "3", secondLines 6 1 "6",
    secondLines 256 1 "256", secondLines 257 3 "257", secondLines small 4 "31-bits",
    secondLines large 32 "255-bits", secondLines 1 0 "1",
    secondLines (2 ^ 65 + 6) 9 "66-bits"].mapM id
  return functions.flatten ++
    (← schemeRuns narrow takes_small "equal-ratio-31-bits" [0, 7, small - 1]) ++
    (← schemeRuns wide takes_large "equal-ratio-255-bits" [2 ^ 200 + 7]) ++ second.flatten

end

end QuodSchemesTests.Support.RunFields
