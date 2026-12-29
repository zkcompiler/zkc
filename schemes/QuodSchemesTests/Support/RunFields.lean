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
model that the library's catalogue means by the deployment (`QuodSchemes.EqualRatioLine.meant`).

The unit takes any number, so six of the numbers are primes and nine are none. The primes are the
two of the tests, of 31 bits and of 255, one of 521 bits, and three small ones: two, whose coin is
from one byte, and three and 257 in more bytes than their elements need, so that a padded format is
read and written. Of the others one has one element, which is written in no bytes. Modulo four, six,
nine and fifteen a product of two elements that are not zero may be zero, and some have no inverse;
nine and fifteen are odd. Modulo 256 in one byte every byte is an element. The elements of
`2 ^ 64 + 1` and of `2 ^ 65 + 6` are longer than a machine's word, and those of `2 ^ 4095 + 1` have
4,096 bits. At this one and at the prime of 521 bits fewer values are run, and no type that holds an
element is tried, since a case has each value written out.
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
  ⟨name, program parameters result [.compute result
      (.function declaration.key statics (List.range parameters.length).reverse)],
    arguments.map (([], ·))⟩

/-- A sample of a type. -/
def sampled (name : String) (type : Ty) : Runs (At takes) :=
  ⟨s!"field.sample.{name}", program [] type [.op type Core.sample.key ⟨[], [type]⟩ []]
    [Core.sample.key], [([], [])]⟩

/-- Whether the modulus is so long that fewer values are run. -/
def long : Bool := 2 ^ 256 < modulus

/-- Elements at both ends of the residues and between. -/
def elements : List Nat :=
  if long (modulus := modulus) then [1, modulus / 2, modulus - 1]
  else [0, 1, 2, modulus / 2, modulus / 2 + 1, modulus - 2, modulus - 1].eraseDups

/-- Elements whose inverse is taken: those above, some small ones, and two near a third of the
modulus. Modulo a composite number some of them have none. -/
def inverted : List Nat :=
  ([3, 4, 5, 7, modulus / 3, modulus / 3 + 1].map (· % modulus) ++
    elements (modulus := modulus)).eraseDups

/-- Naturals whose elements are taken: those beside the modulus, a multiple of it with one more, and
some that are longer than an element and than a machine's word. -/
def naturals : List Nat :=
  [0, 1, 2, modulus - 1, modulus, modulus + 1, 5 * modulus + 1, 2 ^ 32 + 3, 2 ^ 64, 2 ^ 70 + 5,
    modulus ^ 3 + modulus / 2].eraseDups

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

/-- Whether the inverse of an element is the element of a natural. Modulo one an element is written
in no bytes, so there this program alone shows what the inverse is. -/
def inverseIs : Runs (At takes) :=
  ⟨"field.inv.is", program [field, .nat] .bool [
      .compute field (.function key% "field.inv" ⟨[], []⟩ [1]),
      .compute field (.function key% "field.of" ⟨[], []⟩ [1]),
      .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 0])],
    (inverted (modulus := modulus)).flatMap fun value =>
      [0, 1].map fun natural => ([], [element value, .nat natural])⟩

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
  let own := QuodLibrary.Arithmetic.declarations.owned.functions.map fun declaration =>
    called takes (keyName declaration.key) declaration [] [] <|
      if declaration.parameters == [.nat] then (naturals (modulus := modulus)).map ([.nat ·])
      else if declaration.parameters == [field] then
        (inverted (modulus := modulus)).map ([element ·])
      else pairs
  let elementwise := own ++ [inverseIs takes, called takes "field.eq" Core.dataEq [] [field] pairs,
    called takes "field.coin" Core.coinDecode [] [field] (strings.map given),
    called takes "field.read" Core.formatRead [0] [field] (others.map given)]
  if long (modulus := modulus) then elementwise else elementwise ++ [
    sampled takes "element" field,
    sampled takes "mixed" (.tuple [field, .bool, .sequence field (.literal 2),
      .bounded (.literal 5)])] ++
  shapes.flatMap fun (name, type, value) => [
    called takes s!"field.eq.{name}" Core.dataEq [] [type] [[value, value]],
    called takes s!"field.write.{name}" Core.formatWrite [0] [type] [[value]],
    called takes s!"field.read.{name}" Core.formatRead [0] [type]
      ((readings takes type value).map given)]

/-- The lines of the functions modulo a number, which has a name in the file. -/
def functionLines (name : String) : Except String (List String) := do
  let deployment ← units modulus bytes 8
  let lines ← (functions takes).mapM (·.lines (At takes) deployment)
  return deploymentLines s!"field-{name}" deployment ++ lines.flatten

end Functions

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

/-- It takes an odd one of 65 bits. -/
theorem takes_odd : Takes (2 ^ 64 + 1) 9 := by decide +kernel

/-- A prime of 521 bits. -/
def larger : Nat := 2 ^ 521 - 1

/-- An odd number of 4,096 bits, which three divides. -/
def longest : Nat := 2 ^ 4095 + 1

theorem takes_larger : Takes larger 66 := by decide +kernel

theorem takes_longest : Takes longest 512 := by decide +kernel

instance : NeZero larger := ⟨by decide +kernel⟩

instance : NeZero longest := ⟨by decide +kernel⟩

/-- The lines of the file. -/
def lines : Except String (List String) := do
  let functions ← [functionLines (modulus := 2) (bytes := 1) (by decide) "2",
    functionLines (modulus := 3) (bytes := 2) (by decide) "3",
    functionLines (modulus := 6) (bytes := 1) (by decide) "6",
    functionLines (modulus := 256) (bytes := 1) (by decide) "256",
    functionLines (modulus := 257) (bytes := 3) (by decide) "257",
    functionLines takes_small "31-bits", functionLines takes_large "255-bits",
    functionLines (modulus := 1) (bytes := 0) (by decide) "1",
    functionLines takes_composite "66-bits",
    functionLines (modulus := 4) (bytes := 1) (by decide) "4",
    functionLines (modulus := 9) (bytes := 1) (by decide) "9",
    functionLines (modulus := 15) (bytes := 1) (by decide) "15",
    functionLines takes_odd "65-bits", functionLines takes_larger "521-bits",
    functionLines takes_longest "4096-bits"].mapM id
  return functions.flatten ++
    (← schemeRuns narrow takes_small "equal-ratio-31-bits" [0, 7, small - 1]) ++
    (← schemeRuns wide takes_large "equal-ratio-255-bits" [2 ^ 200 + 7])

end

end QuodSchemesTests.Support.RunFields
