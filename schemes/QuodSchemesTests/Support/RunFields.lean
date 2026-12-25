module

public meta import QuodLibraryTests.Support.Primes
public meta import QuodSchemesTests.EqualRatioLine.Runs
public meta import QuodSchemesTests.Support.RunFunctions
public meta import QuodSchemesTests.Support.RunSchemes
import Mathlib.Tactic.Primality

/-!
# Programs over a field as cases of the native interpreter

The arithmetic unit at the integers modulo a prime: its functions, the functions of the core at the
field and at types that hold it, and a sample. Then the prover and the verifier of equal ratio over
the line, at the two widths of a slot that the scheme is run at in Lean.

The primes are the two of the tests, of 31 bits and of 255, and three small ones: two, whose coin
is from one byte; and three and 257 in more bytes than their elements need, so that a padded format
is read and written. That the modulus of 255 bits is a prime is proved here (`large_prime`), since
a run needs a field to run over.
-/

namespace QuodSchemesTests.Support.RunFields

open Demonstrandum Quod.Datum Quod.Datum.Bytes
open QuodSchemesTests.Support.RunCases
open QuodSchemesTests.Support.RunFunctions (alone)
open QuodSchemesTests.Support.RunSchemes (proveAndVerify schemeLines)
open QuodLibrary.Arithmetic (Presented carrier residuesIn field)
open QuodLibraryTests.Primes (large largeField small smallField)
open QuodSchemes.EqualRatioLine (interpretation vocabulary proverCode verifierCode Decided)
open QuodSchemesTests.EqualRatioLine (narrow wide)

/-- The modulus of 255 bits is a prime, by a certificate of Lucas. -/
theorem large_prime : Nat.Prime large := by
  rw [large]
  primality (cert := .witnesses [
    .lucas ⟨2, [2, 3, 65147,
      74058212732561358302231226437062788676166966415465897661863160754340907]⟩,
    .lucas ⟨2, [2, 3, 353, 57467, 132049, 1923133, 31757755568855353,
      75445702479781427272750846543864801]⟩,
    .lucas ⟨7, [2, 3, 5, 75707, 72106336199, 1919519569386763]⟩,
    .lucas ⟨10, [2, 3, 31, 107, 223, 4153, 430751]⟩,
    .lucas ⟨2, [2, 3, 7, 19, 47, 127, 8574133]⟩,
    .lucas ⟨7, [2, 13, 2773320623]⟩, .lucas ⟨5, [2, 2437, 569003]⟩,
    .lucas ⟨2, [2, 3, 7, 103, 991]⟩, .lucas ⟨2, [2, 3, 43, 3727]⟩,
    .lucas ⟨2, [2, 7, 97, 419]⟩, .lucas ⟨17, [2, 5, 1723]⟩, .lucas ⟨26, [2, 3, 7, 131]⟩,
    .lucas ⟨2, [2, 37853]⟩, .lucas ⟨2, [2, 32573]⟩, .lucas ⟨2, [2, 59, 487]⟩,
    .lucas ⟨2, [2, 9463]⟩, .lucas ⟨2, [2, 17, 479]⟩, .lucas ⟨3, [2, 3, 19, 83]⟩,
    .lucas ⟨5, [2, 3, 173]⟩, .lucas ⟨3, [2, 3, 23]⟩, .lucas ⟨2, [2, 3, 7, 29]⟩,
    .lucas ⟨3, [2, 3, 7, 41]⟩])

public meta section

/-! ## The deployment -/

/-- The record of the arithmetic unit at the integers modulo a number: its settings are the modulus
and the number of bytes that an integer is written in. It is of the tests alone. -/
def arithmetic : UnitRecord where
  name := QuodLibrary.Arithmetic.declarations.name
  part := .protocol
  opens := []
  settings := [key% "modulus", key% "bytes"]
  classes := []
  declares := fun _ arguments _ =>
    if arguments.length = 2 then some QuodLibrary.Arithmetic.declarations else none
  meaning := 0

/-- The units of equal ratio over the line, at a modulus in a number of bytes and a width of a
slot. -/
def units (modulus bytes width : Nat) : Except String Deployed :=
  deployed (arithmetic :: QuodLibrary.catalogue.records) 1
    [⟨key% "field", arithmetic.name, [modulus, bytes], []⟩,
      ⟨key% "line", QuodLibrary.Transport.record.name, [width], [sha]⟩]

section Functions

variable {modulus : Nat} [Fact modulus.Prime] (presented : Presented (ZMod modulus))

/-- The interpretation that the functions are run in. The width of a slot is not in them. -/
abbrev At : Interpretation (vocabulary 8) :=
  interpretation 8 narrow.checked (ZMod modulus) presented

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
    (arguments : List (List (Value (modulus := modulus)))) : Runs (At presented) :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, families⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let result := written declaration.result
  ⟨s!"field.{name}", program parameters result [.compute result
      (.function declaration.key statics (List.range parameters.length).reverse)],
    arguments.map (([], ·))⟩

/-- A sample of a type. -/
def sampled (name : String) (type : Ty) : Runs (At presented) :=
  ⟨s!"field.sample.{name}", program [] type [.op type Core.sample.key ⟨[], [type]⟩ []]
    [Core.sample.key], [([], [])]⟩

/-- Elements at both ends of the field and between. -/
def elements : List Nat :=
  [0, 1, 2, modulus / 2, modulus / 2 + 1, modulus - 2, modulus - 1].eraseDups

/-- Types that hold the field, with a value of each. -/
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
    let written := writeValue (At presented).formats 0 _ typed
    let places := (List.range written.length).filter (· % (written.length / 16 + 1) == 0)
    [written, written ++ [9, 8]] ++ places.map written.take ++
      places.flatMap fun place => [1, 0x80].map fun mask => written.modify place (· ^^^ mask)

/-- The bytes of a natural, as many as an element has, the low byte first. -/
def raw (value : Nat) : List UInt8 := QuodLibrary.Arithmetic.naturalBytes presented.width value

def functions : List (Runs (At presented)) :=
  let bytes := fun raw : List UInt8 => (Val.bytes ⟨raw.toArray⟩ : Value (modulus := modulus))
  let pairs := (elements (modulus := modulus)).flatMap fun left =>
    (elements (modulus := modulus)).map fun right => [element left, element right]
  let least := (List.range 100).find? (reduces · modulus) |>.getD 0
  let strings := [0, least - 1, least, least + 1].flatMap fun length =>
    [List.replicate length 255, (List.range length).map fun place => (place * 37 + 1).toUInt8,
      raw presented modulus ++ List.replicate (length - presented.width) 0]
  let others := [modulus, modulus + 1, 256 ^ presented.width - 1].map (raw presented)
  [called presented "add" (QuodLibrary.Arithmetic.function key% "field.add" [field, field] field)
      [] [] pairs,
    called presented "mul" (QuodLibrary.Arithmetic.function key% "field.mul" [field, field] field)
      [] [] pairs,
    called presented "eq" Core.dataEq [] [field] pairs,
    called presented "coin" Core.coinDecode [] [field] (strings.map ([bytes ·])),
    called presented "read" Core.formatRead [0] [field] (others.map ([bytes ·])),
    sampled presented "element" field,
    sampled presented "mixed" (.tuple [field, .bool, .sequence field (.literal 2),
      .bounded (.literal 5)])] ++
  shapes.flatMap fun (name, type, value) => [
    called presented s!"eq.{name}" Core.dataEq [] [type] [[value, value]],
    called presented s!"write.{name}" Core.formatWrite [0] [type] [[value]],
    called presented s!"read.{name}" Core.formatRead [0] [type]
      ((readings presented type value).map ([bytes ·]))]

/-- The lines of the functions over a field, which has a name in the file. -/
def functionLines (name : String) : Except String (List String) := do
  let deployment ← units modulus presented.width 8
  let lines ← (functions presented).mapM (·.lines (At presented) deployment)
  return deploymentLines s!"field-{name}" deployment ++ lines.flatten

end Functions

/-! ## Equal ratio over the line -/

section Scheme

variable {width : Nat} (decided : Decided width) {modulus : Nat} [Fact modulus.Prime]
  (presented : Presented (ZMod modulus))

/-- The runs of the prover and of the verifier, in the scheme's name, at a claim
`(3, 5, 3 * x, 5 * x)`, a witness and a number that says the input of the run. The proof is also
tried at a claim that has no witness. -/
def equalRatio (name : String) (deployment : Deployed) (prover verifier : Program)
    (place exponent witness : Nat) : Except String (List String × List String) :=
  let claim := fun right : Nat => (.tuple [element 3, element 5, element (3 * exponent),
    element right] : Value (modulus := modulus))
  proveAndVerify (interpretation width decided.checked (ZMod modulus) presented) deployment prover
    verifier s!"{name}.{place}" [] [9, place.toUInt8]
    (claim (5 * exponent)) (element witness) [claim (5 * exponent + 1)]
    (each := if width < 32 then 1 else 9)

/-- The lines of the scheme at a width and a field: a run at each witness, and one at a witness of
another claim, whose proof is refused. -/
def schemeRuns (name : String) (witnesses : List Nat) : Except String (List String) := do
  let deployment ← units modulus presented.width width
  let prover : Program := ⟨s!"{name}.prover", proverCode width⟩
  let verifier : Program := ⟨s!"{name}.verifier", verifierCode width⟩
  let run := equalRatio decided presented name deployment prover verifier
  schemeLines name deployment prover verifier <|
    witnesses.zipIdx.map (fun (witness, place) => run place witness witness) ++
      [run witnesses.length 7 8]

end Scheme

/-! ## The cases -/

instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩
instance : Fact (Nat.Prime large) := ⟨large_prime⟩

/-- The lines of the file. -/
def lines : Except String (List String) := do
  let functions ← [functionLines (residuesIn 2 1 (by decide)) "2",
    functionLines (residuesIn 3 2 (by decide)) "3",
    functionLines (residuesIn 257 3 (by decide)) "257", functionLines smallField "31-bits",
    functionLines largeField "255-bits"].mapM id
  return functions.flatten ++
    (← schemeRuns (width := 8) narrow smallField "equal-ratio-31-bits" [0, 7, small - 1]) ++
    (← schemeRuns (width := 64) wide largeField "equal-ratio-255-bits" [2 ^ 200 + 7])

end

end QuodSchemesTests.Support.RunFields
