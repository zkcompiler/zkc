module

public meta import QuodLibrary.Provers
public meta import QuodLibraryTests.Support.Primes
public meta import QuodSchemes.Record
public meta import QuodSchemes.SumCheck.Datum
public meta import QuodSchemesTests.Support.RunFunctions
public meta import QuodSchemesTests.Support.RunSchemes

/-!
# Programs over a field as cases of the native interpreter

The arithmetic unit at the integers modulo a number: its functions, the functions of the core at the
unit's type and at types that hold it, and a sample. Each is run in the model that the library's
catalogue means by a deployment with the unit beside a line, and an element is given by its bytes in
the formats of that model. Then the prover and the verifier of sum-check of a table, at the two
primes of the tests: at the one of 31 bits with slots of 8 bytes and at tables of four sizes, one of
them a row alone, where no coin is drawn.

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
open QuodSchemesTests.Support.RunSchemes (proveAndVerify schemeLines)
open QuodLibrary.Arithmetic (field naturalBytes)
open QuodLibraryTests.Primes (large small)

public meta section

/-! ## The deployment -/

/-- The unit at a modulus in a number of bytes. -/
def fieldUse (modulus bytes : Nat) : UnitUse :=
  ⟨key% "arithmetic", QuodLibrary.Arithmetic.record.name, [modulus, bytes], []⟩

/-- A line with the unit beside it. -/
def choices (modulus bytes : Nat) : DeploymentChoices :=
  ⟨0, .line [4] ⟨key% "line", QuodLibrary.Transport.record.name, [8], [sha]⟩, [],
    [fieldUse modulus bytes]⟩

section Functions

variable {v : Vocabulary} (I : Interpretation v) (modulus bytes : Nat)

/-- The element that a natural is. Where the unit has none this is no value of its type, and a run
that is given it is an error. -/
def element (value : Nat) : Val I.carrier :=
  (valueAt I field (naturalBytes bytes (value % modulus))).toOption.getD (.tuple [])

/-- A function at families of types, on the arguments of the program. -/
def called (name : String) (declaration : FunctionDecl) (naturals : List Nat) (families : List Ty)
    (arguments : List (List (Val I.carrier))) : Runs I :=
  ⟨name, functionOver QuodLibrary.Arithmetic.vocabulary declaration naturals families,
    arguments.map (([], ·))⟩

/-- A sample of a type. -/
def sampled (name : String) (type : Ty) : Runs I :=
  ⟨s!"field.sample.{name}", programOver QuodLibrary.Arithmetic.vocabulary [] type
    [.op type Core.sample.key ⟨[], [type]⟩ []] [Core.sample.key], [([], [])]⟩

/-- Whether the modulus is so long that fewer values are run. -/
def long : Bool := 2 ^ 256 < modulus

/-- Elements at both ends of the residues and between. -/
def elements : List Nat :=
  if long modulus then [1, modulus / 2, modulus - 1]
  else [0, 1, 2, modulus / 2, modulus / 2 + 1, modulus - 2, modulus - 1].eraseDups

/-- Elements whose inverse is taken: those above, some small ones, and two near a third of the
modulus. Modulo a composite number some of them have none. -/
def inverted : List Nat :=
  ([3, 4, 5, 7, modulus / 3, modulus / 3 + 1].map (· % modulus) ++
    elements modulus).eraseDups

/-- Naturals whose elements are taken: those beside the modulus, a multiple of it with one more, and
some that are longer than an element and than a machine's word. -/
def naturals : List Nat :=
  [0, 1, 2, modulus - 1, modulus, modulus + 1, 5 * modulus + 1, 2 ^ 32 + 3, 2 ^ 64, 2 ^ 70 + 5,
    modulus ^ 3 + modulus / 2].eraseDups

/-- Types that hold an element, with a value of each. -/
def shapes : List (String × Ty × Val I.carrier) :=
  let one := element I modulus bytes 1
  let half := element I modulus bytes (modulus / 2)
  let last := element I modulus bytes (modulus - 1)
  [("element", field, last), ("row", .sequence field (.literal 3), .sequence #[one, half, last]),
    ("tuple", .tuple [.nat, field, .bool], .tuple [.nat 300, last, .bool true]),
    ("variant", .variant [.tuple [], field], .inject 1 half)]

/-- What the reader of a format is given for a value: its bytes, whole, with more after them, and at
some sixteen places cut and with a bit of the byte turned. -/
def readings (type : Ty) (value : Val I.carrier) : List (List UInt8) :=
  match decode I.carrier (type.eval [] [] []) value with
  | none => []
  | some typed =>
    let written := writeValue I.formats 0 _ typed
    let places := (List.range written.length).filter (· % (written.length / 16 + 1) == 0)
    [written, written ++ [9, 8]] ++ places.map written.take ++
      places.flatMap fun place => [1, 0x80].map fun mask => written.modify place (· ^^^ mask)

/-- Whether the inverse of an element is the element of a natural. Modulo one an element is written
in no bytes, so there this program alone shows what the inverse is. -/
def inverseIs : Runs I :=
  ⟨"field.inv.is", programOver QuodLibrary.Arithmetic.vocabulary [field, .nat] .bool [
      .compute field (.function key% "field.inv" ⟨[], []⟩ [1]),
      .compute field (.function key% "field.of" ⟨[], []⟩ [1]),
      .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 0])],
    (inverted modulus).flatMap fun value =>
      [0, 1].map fun natural => ([], [element I modulus bytes value, .nat natural])⟩

def functions : List (Runs I) :=
  let raw := naturalBytes bytes
  let element := element I modulus bytes
  let given := fun raw : List UInt8 => [(Val.bytes ⟨raw.toArray⟩ : Val I.carrier)]
  let pairs := (elements modulus).flatMap fun left =>
    (elements modulus).map fun right => [element left, element right]
  let least := (List.range 100).find? (reduces · modulus) |>.getD 0
  let strings := [0, least - 1, least, least + 1].flatMap fun length =>
    [List.replicate length 255, (List.range length).map fun place => (place * 37 + 1).toUInt8,
      raw modulus ++ List.replicate (length - bytes) 0]
  let others := [modulus, modulus + 1, 256 ^ bytes - 1].map raw
  let own := QuodLibrary.Arithmetic.declarations.owned.functions.map fun declaration =>
    called I (keyName declaration.key) declaration [] [] <|
      if declaration.parameters == [.nat] then (naturals modulus).map ([.nat ·])
      else if declaration.parameters == [field] then
        (inverted modulus).map ([element ·])
      else pairs
  let elementwise := own ++ [inverseIs I modulus bytes,
    called I "field.eq" Core.dataEq [] [field] pairs,
    called I "field.coin" Core.coinDecode [] [field] (strings.map given),
    called I "field.read" Core.formatRead [0] [field] (others.map given)]
  if long modulus then elementwise else elementwise ++ [
    sampled I "element" field,
    sampled I "mixed" (.tuple [field, .bool, .sequence field (.literal 2),
      .bounded (.literal 5)])] ++
  (shapes I modulus bytes).flatMap fun (name, type, value) => [
    called I s!"field.eq.{name}" Core.dataEq [] [type] [[value, value]],
    called I s!"field.write.{name}" Core.formatWrite [0] [type] [[value]],
    called I s!"field.read.{name}" Core.formatRead [0] [type]
      ((readings I type value).map given)]

end Functions

/-- The lines of the functions modulo a number, which has a name in the file. An error where the
deployment does not close or has no meaning. -/
def functionLines (name : String) (modulus bytes : Nat) : Except String (List String) := do
  let choices := choices modulus bytes
  let deployment ← closed QuodLibrary.records 1 choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices 1 | throw s!"{name}: no meaning"
  let I := a.model.interpretation
  let lines ← (functions I modulus bytes).mapM (·.lines I deployment)
  return deploymentLines s!"field-{name}" deployment ++ lines.flatten

/-! ## Sum-check over the line -/

/-- Sum-check of a table as its text says it, with its field at a modulus in a number of bytes, and
with slots of so many bytes. -/
def tableOver (modulus bytes width : Nat) : Scheme :=
  let text := QuodSchemes.SumCheck.Table.scheme
  let carrier := match text.choices.carrier with
    | .line purpose use => .line purpose { use with arguments := [width] }
    | other => other
  let uses := text.choices.uses.map ({ · with arguments := [modulus, bytes] })
  { text with choices := { text.choices with carrier, uses } }

/-- The claims at a table with so many columns and `2 ^ n` rows: that the products of its rows have
the sum that they have, and that they have one more. -/
def tableClaims {v : Vocabulary} (I : Interpretation v) (modulus bytes columns n : Nat) :
    Except String (Val I.carrier × Val I.carrier) := do
  let [type, _] := parametersAt QuodSchemes.SumCheck.Table.relation [columns, n]
    | throw "a relation of another shape"
  let rows := (List.range (2 ^ n)).map fun row => (List.range columns).map fun column =>
    (2 ^ 200 + 7) ^ (columns * row + column + 1) % modulus
  let sum := (rows.map (·.foldl (· * ·) 1)).sum
  let claimed := fun result : Nat =>
    match readValue I.formats 0 type ((rows.flatten ++ [result % modulus]).flatMap
        (naturalBytes bytes)) with
    | some (claim, []) => .ok (encode I.carrier type claim)
    | _ => .error "no claim"
  return (← claimed sum, ← claimed (sum + 1))

/-- The scheme over a field, with slots of so many bytes, at tables of some sizes: each a number of
columns and an `n` for `2 ^ n` rows. The programs are those of the instance whose blocks have one
coin. At each size there is a run at each of the two claims, whose proof is also tried at the other
claim, and with one byte in so many of it turned as stands beside the size. -/
def tableLines (name : String) (modulus bytes width : Nat) (sizes : List ((Nat × Nat) × Nat)) :
    Except String (List String) := do
  let text := tableOver modulus bytes width
  let some (whole, prover) := text.made [1, 1] QuodLibrary.catalogue QuodLibrary.provers
    | throw s!"{name}: no instance"
  let deployment ← closed QuodLibrary.records 1 text.choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly text.choices 1 | throw s!"{name}: no meaning"
  let I := a.model.interpretation
  let prover : Program := ⟨s!"{name}.prover", prover⟩
  let verifier : Program := ⟨s!"{name}.verifier", whole.verifier⟩
  schemeLines name deployment prover verifier <|
    sizes.zipIdx.flatMap fun (((columns, n), each), place) => [true, false].map fun holds => do
      let (related, other) ← tableClaims I modulus bytes columns n
      let (claim, other) := if holds then (related, other) else (other, related)
      proveAndVerify I deployment prover verifier s!"{name}.{columns}-{n}-{holds}" [columns, n]
        [9, place.toUInt8] claim (.tuple []) [other] each

/-! ## The cases -/

/-- The lines of the file. -/
def lines : Except String (List String) := do
  let functions ← [functionLines "2" 2 1, functionLines "3" 3 2, functionLines "6" 6 1,
    functionLines "256" 256 1, functionLines "257" 257 3, functionLines "31-bits" small 4,
    functionLines "255-bits" large 32, functionLines "1" 1 0,
    functionLines "66-bits" (2 ^ 65 + 6) 9, functionLines "4" 4 1, functionLines "9" 9 1,
    functionLines "15" 15 1, functionLines "65-bits" (2 ^ 64 + 1) 9,
    functionLines "521-bits" (2 ^ 521 - 1) 66,
    functionLines "4096-bits" (2 ^ 4095 + 1) 512].mapM id
  return functions.flatten ++
    (← tableLines "sum-check-31-bits" small 4 8
      [((2, 0), 1), ((1, 1), 1), ((2, 2), 1), ((3, 5), 9)]) ++
    (← tableLines "sum-check-255-bits" large 32 64 [((2, 2), 9)])

end

end QuodSchemesTests.Support.RunFields
