module

public meta import QuodLibrary.Catalogue
public meta import QuodSchemesTests.Support.RunFunctions

/-!
# The digests of a commitment as cases of the native interpreter

A unit that commits by a hash declares a type of its digests, with a function that packs the bytes
that a hash replied and one that gives them again (`QuodLibrary.Digest`). Here are the two functions
of the tree and of the flat hash, and the functions of the core at the type, at digests of 1, 2, 32
and 33 bytes. Each is run in the model that the library's catalogue means by a deployment with the
two commitments over a line, so the type is found under the key of its use.

A program stands here for each law of the type:

* what is packed is unpacked again (`packed`), and what is unpacked is packed again (`unpacked`);
* two digests as they are said are equal where the digests are (`eq`, of each two of the digests);
* what is written reads back, whatever follows it (`read`, at the bytes of a digest with more after
  them), and what reads was written so (`rewritten`, which reads bytes and writes what it reads,
  and so gives the bytes themselves where they read);
* a digest is written in as many bytes as it has (`write`), so bytes with one less are none.
-/

namespace QuodSchemesTests.Support.RunDigests

open Demonstrandum Quod.Datum Quod.Datum.Bytes
open QuodLibrary.Digest (Names digest noStatics)
open QuodSchemesTests.Support.RunCases
open QuodSchemesTests.Support.RunFunctions (alone)

public meta section

/-! ## The deployment -/

/-- A kind of one natural, whose two commitments are to have a digest each. -/
def kind (key : Key) : KindDecl where
  key := key
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal 1)
  index := .bounded (.literal 1)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 1], [.nat]⟩

/-- A line with the two commitments, whose digests have so many bytes. -/
def choices (width : Nat) : DeploymentChoices :=
  ⟨0, .line [5] ⟨key% "line", QuodLibrary.Transport.record.name, [64], [sha]⟩,
    [⟨kind key% "left", QuodLibrary.HashTree.record.name, [width], [sha]⟩,
      ⟨kind key% "right", QuodLibrary.Flat.record.name, [width], [sha]⟩], []⟩

/-- What a commitment declares, with the names of its type and of its two functions. -/
structure Declares where
  name : String
  names : Names
  vocabulary : Vocabulary

def tree (width : Nat) : Declares :=
  ⟨"tree", QuodLibrary.HashTree.names key% "left",
    QuodLibrary.HashTree.vocabulary key% "left" width⟩
def flat (width : Nat) : Declares :=
  ⟨"flat", QuodLibrary.Flat.names key% "right", QuodLibrary.Flat.vocabulary key% "right" width⟩

/-! ## The programs -/

section Programs

variable {v : Vocabulary} (I : Interpretation v) (width : Nat) (declares : Declares)

/-- A program over what the commitment declares, whose result is its last statement's. -/
def program (parameters : List Ty) (result : Ty) (statements : List Statement) : Resolved :=
  alone {
    vocabulary := declares.vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, parameters, result, ⟨[], []⟩⟩
    body := .mk statements 0 }

/-- A function of the core at the type of a digest that is said, or at one that holds it. -/
def core (declaration : FunctionDecl) (naturals : List Nat) (type : Ty) : Resolved :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, [type]⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let result := written declaration.result
  program declares parameters result [.compute result
    (.function declaration.key statics (List.range parameters.length).reverse)]

/-- Bytes that begin with a digest read and written again, with the bytes after it. No bytes where
none is read. -/
def rewritten : Resolved :=
  let said := declares.names.said
  let pair : Ty := .tuple [said, .bytes]
  let read : Ty := .variant [.tuple [], pair]
  let statics : StaticArgs := ⟨[.literal 0], [said]⟩
  program declares [.bytes] .bytes [
    .compute read (.function Core.formatRead.key statics [0]),
    .branch .bytes .variant 0 [
      .mk [.compute .bytes (.bytes ⟨#[]⟩)] 0,
      .mk [.compute .bytes (.project 0 1), .compute said (.project 1 0),
        .compute .bytes (.function Core.formatWrite.key statics [0]),
        .compute .bytes (.function Core.bytesConcat.key ⟨[], []⟩ [0, 2])] 0]]

/-- The value of a type that some bytes are. An error where they are none, or more than one. -/
def valueAt (type : Ty) (bytes : List UInt8) : Except String (Val I.carrier) :=
  match readValue I.formats 0 (type.eval [] [] []) bytes with
  | some (typed, []) => .ok (encode I.carrier _ typed)
  | _ => .error s!"no value: {brief bytes}"

/-- Digests that differ at the first byte, at the last and at each between: their bytes are at the
edges of what one byte of a natural holds and of what a byte holds. -/
def digests : List (List UInt8) :=
  let rising := (List.range width).map fun place => (place * 37 + 5).toUInt8
  [List.replicate width 0, List.replicate width 127, List.replicate width 128,
    List.replicate width 255, rising, rising.modify 0 (· ^^^ 1),
    rising.modify (width - 1) (· ^^^ 0x80)]

/-- The programs of a commitment, each with what it is run on. -/
def programs : Except String (List (Runs I × Bool)) := do
  let said := declares.names.said
  let replied := digest width
  let pack := Expression.function declares.names.pack noStatics
  let unpack := Expression.function declares.names.unpack noStatics
  let hashed := fun raw : List UInt8 =>
    (Val.sequence (raw.map fun byte => Val.nat byte.toNat).toArray : Val I.carrier)
  let strings := fun raw : List UInt8 => (Val.bytes ⟨raw.toArray⟩ : Val I.carrier)
  let values ← (digests width).mapM (valueAt I said)
  let some rising := (digests width)[4]? | throw "no digest"
  let row : Ty := .sequence said (.literal 2)
  let mixed : Ty := .tuple [.nat, said, .bool]
  let kept ← valueAt I mixed (writeNatural 300 ++ rising ++ [1])
  -- Bytes of a digest, with more after them, with less than a digest, and none.
  let sources := [rising, rising ++ [9], rising ++ rising, rising.take (width - 1), []]
  let run := fun (name : String) (code : Resolved) (arguments : List (List (Val I.carrier))) =>
    (⟨s!"digest-{width}.{declares.name}.{name}", code, arguments.map (([], ·))⟩ : Runs I)
  return [
    (run "pack" (program declares [replied] said [.compute said (pack [0])])
      ((digests width).map ([hashed ·])), true),
    (run "unpack" (program declares [said] replied
      [.compute replied (unpack [0])]) (values.map ([·])),
      true),
    (run "packed" (program declares [replied] replied
      [.compute said (pack [0]), .compute replied (unpack [0])]) ((digests width).map ([hashed ·])),
      true),
    (run "unpacked" (program declares [said] said
      [.compute replied (unpack [0]), .compute said (pack [0])]) (values.map ([·])), true),
    (run "eq" (core declares Core.dataEq [] said)
      (values.flatMap fun left => values.map fun right => [left, right]), true),
    (run "write" (core declares Core.formatWrite [0] said) (values.map ([·])), true),
    (run "read" (core declares Core.formatRead [0] said) (sources.map ([strings ·])), true),
    (run "rewritten" (rewritten declares) (sources.map ([strings ·])), true),
    (run "read.row" (core declares Core.formatRead [0] row)
      ([rising ++ rising, rising ++ rising ++ [9], (rising ++ rising).take (2 * width - 1),
        rising].map ([strings ·])), true),
    (run "write.mixed" (core declares Core.formatWrite [0] mixed) [[kept]], true),
    -- No coin is made of bytes, and the check of code refuses the program.
    (run "coin" (core declares Core.coinDecode [] said)
      ([0, width, 2 * width + 1].map fun length => [strings (List.replicate length 1)]), false)]

end Programs

/-- The lines of the two commitments at digests of so many bytes. An error where the deployment does
not close or has no meaning. -/
def at_ (width : Nat) : Except String (List String) := do
  let choices := choices width
  let deployment ← closed QuodLibrary.records 1 choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices 1 | throw s!"{width}: no meaning"
  let I := a.model.interpretation
  let made ← [tree width, flat width].mapM (programs I width)
  let lines ← made.flatten.mapM fun (runs, checked) => runs.lines I deployment checked
  return deploymentLines s!"digest-{width}" deployment ++ lines.flatten

/-- The lines of the file. -/
def lines : Except String (List String) := do
  return (← [1, 2, 32, 33].mapM at_).flatten

end

end QuodSchemesTests.Support.RunDigests
