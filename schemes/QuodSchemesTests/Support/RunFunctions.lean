module

public meta import DemonstrandumTests.Support.Kinds
public meta import Quod.Datum.Core
public meta import QuodSchemesTests.Support.RunCases

/-!
# The functions of the core as cases of the native interpreter

A small program for each function of the core at some static values, run on values at the edges
of its domain: naturals beside the width of a machine's word and above it, bounds at and beside
the value, and for `format.read` the bytes of a value at each type with each byte turned, cut at
each place, and with a count or a tag that a machine's word would cut to a small one. A value is
compared with itself, and with each value that its bytes give where a byte is turned.
-/

namespace QuodSchemesTests.Support.RunFunctions

open Demonstrandum Quod.Datum Quod.Datum.Bytes
open QuodSchemesTests.Support.RunCases
open DemonstrandumTests.Kinds (counting)

public meta section

abbrev Value := Val counting.carrier

/-- The unit whose functions and kinds the tests' interpretation has, with no hash. -/
def deployment : Deployed :=
  ⟨[own ⟨key% "tests", ⟨key% "tests", 1⟩, [], []⟩ QuodTests.Datum.Check.Provider.vocabulary]⟩

/-! ## Pieces -/

def nat (value : Nat) : Value := .nat value
def bool (value : Bool) : Value := .bool value
def bytes (raw : List UInt8) : Value := .bytes ⟨raw.toArray⟩
def row (items : List Value) : Value := .sequence items.toArray

/-- A definition with an empty vocabulary whose result is its last statement's. -/
def program (naturals : Nat) (parameters : List Ty) (result : Ty) (statements : List Statement)
    (slots : List Signature := []) (packages : List PackageSignature := [])
    (families : List FamilySignature := []) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := families
  interfaces := []
  slots := slots
  packages := packages
  signature := ⟨naturals, parameters, result, ⟨[], []⟩⟩
  body := .mk statements 0

/-- A definition in hand with nothing bound. -/
def alone (code : Def) : Resolved := .mk code 0 [] [] [] []

/-- A function of the core at static values, on the arguments of the program. -/
def called (declaration : FunctionDecl) (naturals : List Nat) (families : List Ty)
    (arguments : List (List Value)) (label : String := "") : Runs counting :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, families⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let result := written declaration.result
  ⟨s!"function.{keyName declaration.key}{label}",
    alone <| program 0 parameters result [.compute result
      (.function declaration.key statics (List.range parameters.length).reverse)],
    arguments.map (([], ·))⟩

/-- A bound that differs by the position of the item: three, and twice the items before it, and
the items after it. -/
def unevenBound : Size := ((Size.literal 3).add ((Size.literal 2).mul (.index 0))).add (.index 1)

/-- Types with a value of each. -/
def shapes : List (String × Ty × Value) := [
  ("bool", .bool, bool true),
  ("nat", .nat, nat (2 ^ 70 + 5)),
  ("bounded", .bounded (.literal 200), nat 199),
  ("bytes", .bytes, bytes [1, 2, 255]),
  ("row", .sequence .nat (.literal 3), row [nat 1, nat 300, nat 0]),
  ("uneven", .sequence (.bounded unevenBound) (.literal 3), row [nat 4, nat 5, nat 6]),
  ("tuple", .tuple [.nat, .bool, .bytes], .tuple [nat 129, bool false, bytes [7]]),
  ("units", .sequence (.tuple []) (.literal 3), row [.tuple [], .tuple [], .tuple []]),
  ("variant", .variant [.tuple [], .nat, .bool, .bytes], .inject 1 (nat 5)),
  ("either", .variant [.nat, .nat], .inject 1 (nat 5)),
  ("select", .bounded (.select [2, 9, 40] (.literal 2)), nat 39)]

/-! ## The formats -/

/-- Bytes that begin as the format of no value, or of a value with other bytes after it. -/
def short : List (List UInt8) := [[], [0], [1, 0], [2, 1], [3, 0], [4, 0], [0x80, 0], [0xc8, 1],
  [0xc7, 1]]

/-- A count or a tag that a word of 32 or of 64 bits would cut to zero or to one. -/
def wide : List (List UInt8) :=
  [2 ^ 32, 2 ^ 32 + 1, 2 ^ 64, 2 ^ 64 + 1].map fun number => writeNatural number ++ [7]

/-- Bytes with some bits of one byte turned, at each place. -/
def turned (written : List UInt8) : List (List UInt8) :=
  (List.range written.length).flatMap fun place =>
    [1, 2, 0x80, 0xff].map fun mask => written.modify place (· ^^^ mask)

/-- What the reader of a format is given for a value: its bytes, whole, with more after them, cut
at each place and with bits of each byte turned; and the bytes above. -/
def readings (type : Ty) (value : Value) : List (List UInt8) :=
  match decode counting.carrier (type.eval [] [] []) value with
  | none => []
  | some typed =>
    let written := writeValue counting.formats 0 _ typed
    [written, written ++ [9, 8]] ++ (List.range written.length).map written.take ++
      turned written ++ short ++ wide

/-- A value, and each other of its type that its bytes give where some bits of one are turned. -/
def near (type : Ty) (value : Value) : List Value :=
  let ground := type.eval [] [] []
  match decode counting.carrier ground value with
  | none => []
  | some typed =>
    value :: (turned (writeValue counting.formats 0 ground typed)).filterMap fun bytes =>
      (readValue counting.formats 0 ground bytes).map (encode counting.carrier ground ·.1)

def formats : List (Runs counting) :=
  shapes.flatMap fun (name, type, value) => [
    called Core.dataEq [] [type] ((near type value).map ([value, ·])) s!".{name}",
    called Core.formatWrite [0] [type] [[value]] s!".{name}",
    called Core.formatRead [0] [type] ((readings type value).map ([bytes ·])) s!".{name}"]

/-! ## The other functions -/

def big : Nat := 2 ^ 70

def arithmetic : List (Runs counting) :=
  let pairs := [(0, 0), (0, 1), (1, 0), (3, 5), (2 ^ 64 - 1, 1), (2 ^ 64, 2 ^ 64), (big, big + 1),
    (big, 5)].map fun (left, right) => [nat left, nat right]
  let decisions := [[false, false], [false, true], [true, false], [true, true]].map (·.map bool)
  [called Core.natLt [] [] pairs, called Core.natAdd [] [] pairs,
    called Core.natMul [] [] pairs, called Core.boolAnd [] [] decisions,
    called Core.boolOr [] [] decisions, called Core.boolNot [] [] [[bool false], [bool true]],
    called Core.dataEq [] [.nat] [[nat big, nat (big + 1)], [nat 1, nat 1]] ".naturals",
    called Core.dataEq [] [.bytes] [[bytes [1], bytes [1, 0]], [bytes [], bytes []]] ".strings",
    called Core.dataEq [] [.sequence .bool (.literal 2)]
      [[row [bool true, bool false], row [bool true, bool true]]] ".rows",
    called Core.bytesConcat [] [] ([([], []), ([1], []), ([], [2]), ([1, 2], [3])].map
      fun (left, right) => [bytes left, bytes right])]

def below : List (Runs counting) :=
  let each := fun count : Nat => (List.range count).map fun value => [nat value]
  [called Core.boundedIs [5] [] ([(3, 3), (3, 4), (7, 4), (big, 0)].map
      fun (left, right) => [nat left, nat right]),
    called Core.boundedOf [5] [] ([0, 4, 5, 6, big].map fun value => [nat value]),
    called Core.boundedOf [0] [] [[nat 0]] ".none",
    called Core.boundedNatural [5] [] [[nat 0], [nat 4]],
    called Core.boundedAdd [3, 4] [] [[nat 0, nat 0], [nat 2, nat 3], [nat 1, nat 2]],
    called Core.boundedLeft [3, 4] [] [[nat 0], [nat 2]],
    called Core.boundedPair [3, 4] [] [[nat 0, nat 3], [nat 2, nat 1], [nat 1, nat 0]],
    called Core.boundedSplit [3, 4] [] (each 12),
    called Core.boundedReverse [5] [] (each 5),
    called Core.boundedBits [3] [] (each 8),
    called Core.boundedBits [0] [] [[nat 0]] ".none"]

def sequences : List (Runs counting) :=
  let four := row [nat 10, nat 11, nat 12, nat 13]
  let places := (List.range 4).map nat
  [called Core.sequenceGet [1, 2] [.nat] [[four]],
    called Core.sequenceGet [2, 0] [.bounded unevenBound] [[row [nat 4, nat 5, nat 6]]] ".uneven",
    called Core.sequenceItem [4] [.nat] (places.map ([four, ·])),
    called Core.sequenceUpdate [4] [.nat] (places.map ([four, ·, nat big])),
    called Core.sequenceAppend [4, 1] [.nat] [[four, row [nat 9]]],
    called Core.sequenceAppend [0, 1] [.nat] [[row [], row [nat 9]]] ".empty",
    called Core.sequenceChunks [2, 3] [.nat] [[row ((List.range 6).map nat)]],
    called Core.sequenceChunks [0, 3] [.nat] [[row []]] ".none",
    called Core.sequenceChunks [3, 0] [.nat] [[row []]] ".empty"]

/-- Coins: a size that divides the number of strings, one that is at most its root, and one that
is neither, at no byte and at some. Of those that do not divide the number of the strings of one
byte, the greatest that is at most its root is 15. -/
def coins : List (Runs counting) :=
  let sizes := [1, 3, 15, 16, 17, 256, 257, 512, 65536].map fun size =>
    (toString size, Ty.bounded (.literal size))
  (("bool", .bool) :: sizes).map fun (name, type) =>
    called Core.coinDecode [] [type] ([[], [7], [255], [1, 2], [254, 1],
      [2, 0], [1, 2, 3, 4], [9, 0, 0, 200]].map ([bytes ·])) s!".{name}"

/-- The programs of the functions with their runs. -/
def all : List (Runs counting) := arithmetic ++ below ++ sequences ++ coins ++ formats

/-- The functions of the core that no program calls. -/
def uncalled : List String :=
  Core.vocabulary.functions.filterMap fun declaration =>
    let name := keyName declaration.key
    if all.any fun runs => runs.name == s!"function.{name}" ||
        runs.name.startsWith s!"function.{name}." then none else some name

#guard uncalled == []

end

end QuodSchemesTests.Support.RunFunctions
