module

public meta import QuodSchemesTests.EqualLogarithm.Programs
public meta import QuodSchemesTests.Support.RunFunctions
public meta import QuodSchemesTests.Support.RunSchemes

/-!
# Programs over a group of residues as cases of the native interpreter

The unit of a group of residues with its scalars: its functions, and the functions of the core at
the type of the group, of whose bytes a reader tests whether they are an element. Each is run in the
model that the library's catalogue means by a deployment with the unit beside a line, and a value is
given by its bytes in the formats of that model. Then the prover and the verifier of the equality of
two logarithms over the line, at the first and the last of the groups below.

The unit is used at eight pairs of a modulus and an order:

* 23 and 11, of which each string of one byte is read, and each sum and each multiple is taken;
* 15 and 2, which has four elements, more than its order, in more bytes than they need;
* 15 and 16, an order above the modulus, with a scalar above every residue and one that is the
  modulus less one;
* 256 and 2, where one byte holds the residues and no greater number;
* 2 and 1, with one element and one scalar;
* a power of two of 129 bits, an even modulus of more than one word, and an order at which some odd
  residues are elements and others are none;
* a prime of 127 bits and an order of 327, longer than the modulus and than 256 bits;
* a modulus of 4,096 bits and an order of 256, the group in which an election system encrypts votes:
  the standard baseline parameters of the ElectionGuard Design Specification, version 2.1.0, section
  3.1.1.
-/

namespace QuodSchemesTests.Support.RunGroups

open Demonstrandum Quod.Datum Quod.Datum.Bytes
open QuodLibrary.Arithmetic (naturalBytes)
open QuodLibrary.PrimeGroup (field group)
open QuodSchemesTests.Support.RunCases
open QuodSchemesTests.Support.RunFunctions (alone)
open QuodSchemesTests.Support.RunSchemes (proveAndVerify schemeLines)

public meta section

/-! ## The deployment -/

/-- The numbers of a use of the unit. -/
structure Numbers where
  modulus : Nat
  order : Nat
  bytes : Nat
  scalarBytes : Nat

/-- The unit at some numbers. -/
def groupUse (numbers : Numbers) : UnitUse :=
  ⟨key% "prime_group", QuodLibrary.PrimeGroup.record.name,
    [numbers.modulus, numbers.order, numbers.bytes, numbers.scalarBytes], []⟩

/-- A line with the unit beside it. -/
def choices (numbers : Numbers) : DeploymentChoices :=
  ⟨0, .line [5] ⟨key% "line", QuodLibrary.Transport.record.name, [64], [sha]⟩, [],
    [groupUse numbers]⟩

section Functions

variable {v : Vocabulary} (I : Interpretation v) (numbers : Numbers)

/-- The value of a type that some bytes are. An error where they are none, or more than one. -/
def valueAt (type : Ty) (bytes : List UInt8) : Except String (Val I.carrier) :=
  match readValue I.formats 0 (type.eval [] [] []) bytes with
  | some (typed, []) => .ok (encode I.carrier _ typed)
  | _ => .error s!"no value: {brief bytes}"

/-- The element of the group that a natural is. -/
def element (natural : Nat) : Except String (Val I.carrier) :=
  valueAt I group (naturalBytes numbers.bytes natural)

/-- The scalar that a natural is. -/
def scalar (natural : Nat) : Except String (Val I.carrier) :=
  valueAt I field (naturalBytes numbers.scalarBytes natural)

/-- A program over the unit whose result is its last statement's. -/
def program (parameters : List Ty) (result : Ty) (statements : List Statement) : Resolved :=
  alone {
    vocabulary := QuodLibrary.PrimeGroup.vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, parameters, result, ⟨[], []⟩⟩
    body := .mk statements 0 }

/-- A function at families of types, on the arguments of the program. -/
def called (name : String) (declaration : FunctionDecl) (naturals : List Nat) (families : List Ty)
    (arguments : List (List (Val I.carrier))) : Runs I :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, families⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let result := written declaration.result
  ⟨s!"group.{name}", program parameters result [.compute result
      (.function declaration.key statics (List.range parameters.length).reverse)],
    arguments.map (([], ·))⟩

/-- Bytes that the reader of a scalar is given: the least scalars, the numbers beside the order, the
greatest number of these bytes, a byte less than a scalar has, no byte, and a scalar with bytes
after it. -/
def scalarStrings : List (List UInt8) :=
  ([0, 1, numbers.order - 1, numbers.order, numbers.order + 1, 256 ^ numbers.scalarBytes - 1].map
    (naturalBytes numbers.scalarBytes)) ++
    [List.replicate (numbers.scalarBytes - 1) 1, [], naturalBytes numbers.scalarBytes 0 ++ [7, 7]]

/-- What is tried at some numbers: residues of the group, scalars, and strings of bytes that the
reader of an element is given. -/
structure Tried where
  elements : List Nat
  scalars : List Nat
  strings : List (List UInt8)

/-- The functions of the unit and those of the core at the type of the group. The reader of a
format is given the strings, and the first of them for the second element of a row. -/
def functions (tried : Tried) : Except String (List (Runs I)) := do
  let elements ← tried.elements.mapM (element I numbers)
  let scalars ← tried.scalars.mapM (scalar I numbers)
  let pairs := elements.flatMap fun left => elements.map fun right => [left, right]
  let given := fun raw : List UInt8 => [(Val.bytes ⟨raw.toArray⟩ : Val I.carrier)]
  let sum := QuodLibrary.PrimeGroup.function
  let some first := tried.elements.head? | throw "no element"
  let row : Ty := .sequence group (.literal 2)
  let mixed : Ty := .tuple [.nat, group, field]
  let front := naturalBytes numbers.bytes first
  let last := naturalBytes numbers.scalarBytes (numbers.order - 1)
  let kept ← valueAt I mixed (writeNatural 300 ++ front ++ last)
  return [called I "add" (sum key% "group.add" [group, group] group) [] [] pairs,
    called I "scale" (sum key% "group.scale" [field, group] group) [] []
      (scalars.flatMap fun scalar => elements.map fun one => [scalar, one]),
    called I "scalar.add" (sum key% "field.add" [field, field] field) [] []
      (scalars.zipWith (fun left right => [left, right]) scalars.reverse),
    called I "scalar.mul" (sum key% "field.mul" [field, field] field) [] []
      (scalars.zipWith (fun left right => [left, right]) scalars.reverse),
    called I "eq" Core.dataEq [] [group] (pairs.take 40),
    called I "write" Core.formatWrite [0] [group] (elements.map ([·])),
    called I "read" Core.formatRead [0] [group] (tried.strings.map given),
    called I "read.row" Core.formatRead [0] [row]
      ((tried.strings.take 24).map fun raw => given (front ++ raw)),
    called I "scalar.read" Core.formatRead [0] [field] ((scalarStrings numbers).map given),
    called I "write.mixed" Core.formatWrite [0] [mixed] [[kept]],
    called I "scalar.coin" Core.coinDecode [] [field]
      ([numbers.scalarBytes, 2 * numbers.scalarBytes].map fun length =>
        given ((List.range length).map fun place => (place * 37 + 5).toUInt8))]

/-- A coin of the group, made of bytes: there is none, and the check of code refuses it. -/
def coin : Runs I :=
  called I "coin" Core.coinDecode [] [group]
    ([0, numbers.bytes, 2 * numbers.bytes + 1].map fun length =>
      [.bytes ⟨(List.replicate length 1).toArray⟩])

end Functions

/-- The lines of the functions at some numbers, which have a name in the file. An error where the
deployment does not close or has no meaning. -/
def functionLines (name : String) (numbers : Numbers) (tried : Tried) :
    Except String (List String) := do
  let choices := choices numbers
  let deployment ← closed QuodLibrary.records 1 choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices 1 | throw s!"{name}: no meaning"
  let I := a.model.interpretation
  let lines ← (← functions I numbers tried).mapM (·.lines I deployment)
  return deploymentLines s!"group-{name}" deployment ++ lines.flatten ++
    (← (coin I numbers).lines I deployment (checked := false))

/-! ## The cases -/

/-- Each residue modulo a number whose power by an order is one, where the numbers are small. -/
def members (numbers : Numbers) : List Nat :=
  (List.range numbers.modulus).filter fun residue =>
    residue ^ numbers.order % numbers.modulus == 1 % numbers.modulus

/-- What is tried of a small group: all of it, and all naturals of its bytes up to so many. -/
def small (numbers : Numbers) (most : Nat) : Tried where
  elements := members numbers
  scalars := (List.range numbers.order).take 16
  strings := ((List.range (min most (256 ^ numbers.bytes))).map (naturalBytes numbers.bytes)) ++
    [List.replicate (numbers.bytes - 1) 1, [], naturalBytes numbers.bytes 1 ++ [7, 7]]

/-- What is tried of a group by hand: some of its elements, the scalars at both ends and one
between, and as strings the elements, numbers beside the group, and an element with a byte less. -/
def chosen (numbers : Numbers) (elements others : List Nat) : Tried where
  elements := elements
  scalars := [0, 1, 2, numbers.order / 2, numbers.order - 2, numbers.order - 1]
  strings := (elements ++ others).map (naturalBytes numbers.bytes) ++
    [naturalBytes (numbers.bytes - 1) 1]

/-- The odd residues modulo a power of two whose powers by the order are one: those beside a
multiple of `2 ^ 28`. -/
def even : Numbers := ⟨2 ^ 128, 2 ^ 100, 17, 13⟩

/-- The residues modulo a prime that zero is not, at a multiple of their number. -/
def long : Numbers := ⟨2 ^ 127 - 1, (2 ^ 127 - 2) * 2 ^ 200, 16, 41⟩

/-- A long number by its parts of 88 hexadecimal digits, the highest first. -/
def fromParts (parts : List Nat) : Nat :=
  parts.foldl (fun number part => number * 16 ^ 88 + part) 0

/-- The modulus of the election system, of 4,096 bits. -/
def modulus : Nat :=
  fromParts [
    0x00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffb17217f7d1cf79abc9e3b39803f2f6af40f343267298b62d8a0d175b8baafa2be7b876206debac98,
    0x559552fb4afa1b10ed2eae35c138214427573b291169b8253e96ca16224ae8c51acbda11317c387eb9ea9bc3,
    0xb136603b256fa0ec7657f74b72ce87b19d6548caf5dfa6bd38303248655fa1872f20e3a2da2d97c50f3fd5c6,
    0x07f4ca11fb5bfb90610d30f88fe551a2ee569d6dfc1efa157d2e23de1400b39617460775db8990e5c943e732,
    0xb479cd33cccc4e659393514c4c1a1e0bd1d6095d25669b333564a3376a9c7f8a5e148e82074db6015cfe7aa3,
    0x0c480a5417350d2c955d5179b1e17b9dae313cdb6c606cb1078f735d1b2db31b5f50b5185064c18b4d162db3,
    0xb365853d7598a1951ae273ee5570b6c68f96983496d4e6d330af889b44a02554731cdc8ea17293d1228a4ef9,
    0x8d6f5177fbcf0755268a5c1f9538b98261affd446b1ca3cf5e9222b88c66d3c5422183edc99421090bbb16fa,
    0xf3d949f236e02b20cee886b905c128d53d0bd2f9621363196af503020060e49908391a0c57339ba2beba7d05,
    0x2ac5b61cc4e9207cef2f0ce2d7373958d762265890445744fb5f2da4b751005892d356890defe9cad9b9d4b7,
    0x13e06162a2d8fdd0df2fd608ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

/-- The order of its group. -/
def order : Nat := 2 ^ 256 - 189

/-- The element whose multiples are its group: the power of two by the cofactor. -/
def generator : Nat := QuodLibrary.PrimeGroup.power modulus 2 ((modulus - 1) / order)

/-- What is tried of it: one, the generator, and multiples of the generator, with scalars at both
ends and between. The strings are these elements, and numbers beside the group: zero, two, eight,
the numbers at and beside the modulus, an element plus the modulus, the greatest number of these
bytes, and an element with a byte less. -/
def large : Tried :=
  let power := QuodLibrary.PrimeGroup.power modulus generator
  let elements := [1, generator, power (2 ^ 200 + 7), power (order - 1)]
  let strings := elements ++ [0, 2, 8, modulus - 1, modulus, modulus + 1, 256 ^ 512 - 1,
    modulus - generator]
  { elements, scalars := [0, 1, 2, 2 ^ 255 + 12345, order - 1]
    strings := strings.map (naturalBytes 512) ++ [naturalBytes 511 1] }

/-! ## The equality of two logarithms over the line -/

/-- The deployment that the text of the scheme chooses, with its group at some numbers. -/
def logarithmChoices (numbers : Numbers) : DeploymentChoices :=
  let chosen := QuodSchemes.EqualLogarithm.Line.choices
  { chosen with uses := chosen.uses.map ({ · with arguments := (groupUse numbers).arguments }) }

/-- The claim that is two elements, a multiple of the first and a multiple of the second. A scalar
that both are taken by is its witness. Where they are taken by two scalars below the order, it has
none, if each element has the order of the group. -/
def claimed {v : Vocabulary} (I : Interpretation v) (numbers : Numbers) (first second : Nat)
    (left right : Nat) : Except String (Val I.carrier) := do
  let multiple := QuodLibrary.PrimeGroup.power numbers.modulus
  return .tuple (← [first, second, multiple first left, multiple second right].mapM
    (element I numbers))

/-- The scheme over a group, at two of its elements: a run at each of some scalars, and one at a
scalar that is no witness of its claim. Each proof is also tried at a claim that has no witness, and
with one byte in so many of it turned as is given. -/
def logarithmLines (name : String) (numbers : Numbers) (first second : Nat) (witnesses : List Nat)
    (each : Nat) : Except String (List String) := do
  let choices := logarithmChoices numbers
  let deployment ← closed QuodLibrary.records 1 choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices 1 | throw s!"{name}: no meaning"
  let I := a.model.interpretation
  let claim := claimed I numbers first second
  let prover : Program := ⟨s!"{name}.prover", EqualLogarithm.Programs.prover⟩
  let verifier : Program := ⟨s!"{name}.verifier", EqualLogarithm.Programs.verifier⟩
  let run := fun (place exponent witness : Nat) => do
    proveAndVerify I deployment prover verifier s!"{name}.{place}" [] [9, place.toUInt8]
      (← claim exponent exponent) (← scalar I numbers witness)
      [← claim exponent (exponent + 1)] each
  schemeLines name deployment prover verifier <|
    witnesses.zipIdx.map (fun (witness, place) => run place witness witness) ++
      [run witnesses.length 7 8]

/-- The lines of the file. -/
def lines : Except String (List String) := do
  let small := fun (name : String) (numbers : Numbers) (most : Nat) =>
    functionLines name numbers (small numbers most)
  let made ← [small "23-11" ⟨23, 11, 1, 1⟩ 256, small "15-2" ⟨15, 2, 2, 3⟩ 32,
    small "15-16" ⟨15, 16, 1, 1⟩ 32, small "256-2" ⟨256, 2, 1, 1⟩ 256,
    small "2-1" ⟨2, 1, 1, 1⟩ 4,
    functionLines "even" even (chosen even [1, 2 ^ 28 + 1, 2 ^ 64 - 1, 2 ^ 128 - 1]
      [0, 2, 3, 2 ^ 27 + 1, 2 ^ 64, 2 ^ 127, 2 ^ 128, 2 ^ 128 + 1]),
    functionLines "long" long (chosen long [1, 2, 2 ^ 100 + 9, 2 ^ 127 - 2]
      [0, 2 ^ 127 - 1, 2 ^ 127, 2 ^ 128 - 1]),
    functionLines "election" ⟨modulus, order, 512, 32⟩ large].mapM id
  return made.flatten ++
    (← logarithmLines "equal-logarithm-23-11" ⟨23, 11, 1, 1⟩ 2 3 [0, 7, 10] 1) ++
    (← logarithmLines "equal-logarithm-election" ⟨modulus, order, 512, 32⟩ generator
      (QuodLibrary.PrimeGroup.power modulus generator (2 ^ 200 + 7)) [2 ^ 255 + 12345] 210)

end

end QuodSchemesTests.Support.RunGroups
