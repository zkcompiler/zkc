module

public meta import QuodLibrary.Transport.Unit
public meta import QuodSchemesTests.Support.RunHandles

/-!
# The rule of a hash's input as cases of the native interpreter

Programs that ask a hash directly. A unit of these tests has a hash at any type of data and a hash
of any number of bytes, so an input holds static types and naturals, and two operations that differ
in these alone have two inputs. Another has a hash with a type that no argument has, so that the
type may hold a handle, and it is used under keys that make a tag longer than one byte counts. The
line's unit is used at widths and capacities whose seeds are longer than a block of the hash, and
its functions are run at the edges of their domains.

The functions that a name stands for are computed at lengths that no run has too (`outputs`).
-/

namespace QuodSchemesTests.Support.RunHashes

open Demonstrandum Quod.Datum Quod.Datum.Bytes
open QuodSchemesTests.Support.RunCases QuodSchemesTests.Support.RunFunctions
open QuodSchemesTests.Support.RunForms (empty noStatics)

@[expose] public meta section

def carrier : Carriers := fun _ => Unit

/-! ## A unit of hashes -/

def digest (width : Size) : Ty := .sequence (.bounded (.literal 256)) width

/-- A hash of a value at a type, and one whose reply is as long as its natural. -/
def typed : OperationDecl :=
  ⟨.declared key% "hash.typed", ⟨0, [.data]⟩, [.parameter 0 [], .bytes], digest (.literal 32)⟩
def sized : OperationDecl :=
  ⟨.declared key% "hash.sized", ⟨1, []⟩, [.bytes], digest (.parameter 0)⟩
/-- A hash whose reply is strings that are each one byte longer than the one before. -/
def stepped : OperationDecl :=
  ⟨.declared key% "hash.stepped", ⟨1, []⟩, [.bytes],
    .sequence (digest (.index 0)) (.parameter 0)⟩

/-- A hash that is declared at any type, a type of handles among them, and is asked at data. -/
def unbounded : OperationDecl :=
  ⟨.declared key% "hash.any", ⟨0, [.any]⟩, [.parameter 0 []], digest (.literal 32)⟩
/-- A hash whose reply is bytes at one natural, 255, and at no other. -/
def raised : OperationDecl :=
  ⟨.declared key% "hash.raised", ⟨1, []⟩, [.bytes],
    .sequence (.bounded ((Size.parameter 0).add (.literal 1))) (.literal 4)⟩

/-- A hash whose reply is one byte, which stands in no sequence. -/
def single : OperationDecl :=
  ⟨.declared key% "hash.byte", ⟨0, []⟩, [.bytes], .bounded (.literal 256)⟩

def words : Vocabulary := ⟨[], [], [unbounded, single, sized, typed, raised, stepped], []⟩

def hashes : Interpretation words where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ()

def hashesUse : Deployed :=
  .one ⟨key% "tests", ⟨key% "hashes", 3⟩, [7, 300], [sha]⟩ words

/-- One operation with the parameters of the program as its arguments. -/
def asking (vocabulary : Vocabulary) (declaration : OperationDecl) (naturals : List Nat)
    (types : List Ty) : Resolved :=
  let statics : StaticArgs := ⟨naturals.map Size.literal, types⟩
  let written := Ty.instantiate statics.naturals statics.families
  let parameters := declaration.parameters.map written
  let reply := written declaration.reply
  alone { program 0 parameters reply [.op reply declaration.key statics
      (List.range parameters.length).reverse] with
    vocabulary := vocabulary
    signature := ⟨0, parameters, reply, ⟨[declaration.key], []⟩⟩ }

/-- The hash at each type of the shapes, and at three naturals that write as one. -/
def types : List (Runs hashes) :=
  let more := [("ten", Ty.bounded (.literal 10), nat 5), ("eleven", .bounded (.literal 11), nat 5),
    ("natural", .nat, nat 5), ("longer", .sequence .nat (.literal 2), row [nat 5, nat 5])]
  (shapes ++ more).map fun (name, type, value) =>
    ⟨s!"hash.typed.{name}", asking words typed [] [type],
      [[], [1, 2, 3]].map fun raw => ([], [value, bytes raw])⟩

/-- Replies that end inside a block of the hash, at its end, and some blocks later, and the byte by
itself. -/
def widths : List (Runs hashes) :=
  [0, 1, 16, 32, 33, 64, 130, 300].map (fun width =>
    ⟨s!"hash.sized.{width}", asking words sized [width] [], [([], [bytes [1, 2, 3]])]⟩) ++
  [⟨"hash.byte", asking words single [] [], [([], [bytes [1, 2, 3]])]⟩]

/-- Arguments whose bytes are as many as a full piece has, or two of them, and one byte fewer or
more: a string alone, a string with another one after it or before it, and a row of naturals of one
byte. -/
def pieces : List (Runs hashes) :=
  let long : Nat → Value := fun length => bytes ((List.range length).map UInt8.ofNat)
  let lengths := [126, 127, 128, 253, 254, 255]
  [⟨"hash.piece", asking words sized [32] [], lengths.map fun length => ([], [long length])⟩,
    ⟨"hash.piece.first", asking words typed [] [.bytes],
      lengths.map fun length => ([], [long length, bytes [1, 2, 3]])⟩,
    ⟨"hash.piece.second", asking words typed [] [.bytes],
      lengths.map fun length => ([], [bytes [1, 2, 3], long length])⟩,
    ⟨"hash.piece.row", asking words typed [] [.sequence .nat (.literal 127)],
      [([], [row (List.replicate 127 (nat 5)), bytes [1, 2, 3]])]⟩]

/-- Replies whose items differ in their lengths, the first of no byte. -/
def steps : List (Runs hashes) :=
  [1, 2, 5].map fun count =>
    ⟨s!"hash.stepped.{count}", asking words stepped [count] [], [([], [bytes [1, 2, 3]])]⟩

/-- Operations that have an input at what they are asked at, which their declarations do not say:
at three types of data, and at the one natural. -/
def asked : List (Runs hashes) :=
  (shapes.take 3).map (fun (name, type, value) =>
    ⟨s!"hash.any.{name}", asking words unbounded [] [type], [([], [value])]⟩) ++
  [⟨"hash.raised", asking words raised [255] [], [([], [bytes [1, 2, 3]])]⟩]

/-- The same uses, each with a name that no function has. -/
def nameless : Deployed :=
  { hashesUse with uses := hashesUse.uses.map fun (use, declared) =>
      ({ use with implementations := [.named key% "sha2-256"] }, declared) }

-- A case holds what a hash answers. Where the name of a use is not known there is no case: no value
-- that a number chooses stands in the place of the answer.
#guard asked.all fun runs =>
  (Runs.lines hashes hashesUse runs).isOk && !(Runs.lines hashes nameless runs).isOk

/-! ## Static types that hold a handle, and tags of many bytes -/

/-- A hash with a type that no argument has, which may hold a handle. -/
def beside : OperationDecl :=
  ⟨.declared key% "hash.beside", ⟨1, [.any]⟩, [.bytes], digest (.parameter 0)⟩

/-- The words of the cells (`QuodSchemesTests.Support.RunHandles`), with that hash. -/
def labelled : Vocabulary := { RunHandles.words with operations := [beside] }

def labels : Interpretation labelled where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  carrier := RunHandles.cells.carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := RunHandles.cells.functions

/-- Types that hold a handle: at a natural and a type, at another of each, and within others. -/
def holding : List (String × Ty) :=
  let cell := fun (length : Nat) (item : Ty) => Ty.handle key% "cell" [.literal length] [item]
  [("handle", cell 300 .nat), ("longer", cell 301 .nat), ("other", cell 300 .bool),
    ("within", .tuple [.sequence (cell 1 RunHandles.rising) (.literal 2),
      .variant [empty, cell 0 .bytes]])]

/-- A use under a key of so many bytes. -/
def longUse (count : Nat) : UnitUse :=
  ⟨.ofBytes ⟨Array.replicate count 97⟩, ⟨key% "tests", 1⟩, [7, 300], [sha]⟩

-- One byte counts up to 127 bytes of a tag, and two bytes count 128 of them.
#guard [102, 103, 274].map (fun count => (HashRule.tag (longUse count) beside.key).length) =
  [127, 128, 300]

/-- The hash at each type that holds a handle, under a key of so many bytes. -/
def tagged (count : Nat) : Except String (List String) := do
  let deployment : Deployed := .one (longUse count) labelled
  let runs : List (Runs labels) := holding.map fun (name, type) =>
    ⟨s!"key-{count}.{name}", asking labelled beside [40] [type],
      [[], [1, 2, 3]].map fun raw => ([], [bytes raw])⟩
  return deploymentLines s!"key-{count}" deployment ++
    (← runs.mapM (Runs.lines labels deployment)).flatten

/-! ## The functions by themselves -/

/-- The numbers of bytes of an input and of an output that each function is asked at beside the
runs: a long input, and outputs of 257 and of 65,537 hashes of 32 bytes, where the number of the
last hash takes two bytes and three. -/
def lengths : List (Nat × Nat) := [(65537, 40), (3, 257 * 32), (3, 65537 * 32)]

/-- What each function that is known gives there, a line for each: its name, the two numbers, and
the output by its number of bytes and the first eight bytes of its SHA-256. The byte of an input at
a place is the place modulo 251, a prime, so that the bytes do not repeat with the blocks of a
hash. -/
def outputs : List String :=
  HashRule.functions.flatMap fun (name, function) => lengths.map fun (length, count) =>
    let input := (List.range length).map fun place => (place % 251).toUInt8
    s!"{keyName name} {length} {count} {brief (function.bytes input count)}"

/-! ## The line's unit -/

/-- The line's unit at a width and a capacity, where its vocabulary passes its check. -/
def lineAt (width capacity : Nat)
    (checked : (QuodLibrary.Transport.vocabulary width capacity).check = .ok ()) :
    Interpretation (QuodLibrary.Transport.vocabulary width capacity) where
  checked := checked
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := (QuodLibrary.Transport.entry carrier width capacity).functions

/-- The slot of a seed at positions in it and past it. -/
def slotOf (width capacity : Nat) : Resolved :=
  let found : Ty := .variant [empty, .tuple [.bytes, .nat]]
  alone { program 0 [QuodLibrary.Transport.seed width capacity, .nat] found
      [.compute found (.function QuodLibrary.Transport.slot.key
        ⟨[.literal width, .literal capacity], []⟩ [1, 0])] with
    vocabulary := QuodLibrary.Transport.vocabulary width capacity }

/-- Whether bytes are frames end to end. -/
def framed (width capacity : Nat) : Resolved :=
  alone { program 0 [.bytes] .bool
      [.compute .bool (.function QuodLibrary.Transport.chunked.key noStatics [0])] with
    vocabulary := QuodLibrary.Transport.vocabulary width capacity }

/-- Bytes that are frames end to end and that are not, some with a length that a machine's word
would cut. -/
def frames : List (List UInt8) :=
  [[], [0], [1, 7], [2, 7], [2, 7, 8, 0, 1, 9], [2, 7, 8, 0, 1], [0x80, 0], [0x80],
    writeNatural (2 ^ 32 + 1) ++ [7], writeNatural (2 ^ 64 + 1) ++ [7]]

/-- The cases of the line's unit at a width and a capacity. -/
def line (width capacity : Nat) : Except String (List String) :=
  if checked : (QuodLibrary.Transport.vocabulary width capacity).check = .ok () then do
    let I := lineAt width capacity checked
    let name := s!"line-{width}-{capacity}"
    let record := QuodLibrary.Transport.record
    let deployment ← deployed [record] capacity [] [⟨key% "line", record.name, [width], [sha]⟩]
    let nat := fun value : Nat => (.nat value : Val I.carrier)
    let slot := fun place => ((List.range width).map fun byte => nat ((10 * place + byte) % 256))
    let seed : Val I.carrier :=
      .sequence ((List.range capacity).map fun place => .sequence (slot place).toArray).toArray
    let runs : List (Runs I) := [
      ⟨s!"{name}.hash", asking (QuodLibrary.Transport.vocabulary width capacity)
        (QuodLibrary.Transport.hash width capacity) [] [],
        [[], [1, 2, 3]].map fun raw => ([], [.bytes ⟨raw.toArray⟩])⟩,
      ⟨s!"{name}.slot", slotOf width capacity,
        [0, 1, capacity - 1, capacity, capacity + 1, 2 * capacity, 2 ^ 70].map
          fun position => ([], [seed, nat position])⟩,
      ⟨s!"{name}.frames", framed width capacity,
        frames.map fun raw => ([], [.bytes ⟨raw.toArray⟩])⟩]
    return deploymentLines name deployment ++ (← runs.mapM (Runs.lines I deployment)).flatten
  else throw "a vocabulary of the line's unit is not checked"

/-- The cases of the rule. -/
def lines : Except String (List String) := do
  let direct ← (types ++ widths ++ pieces ++ steps ++ asked).mapM (Runs.lines hashes hashesUse)
  return deploymentLines "hashes" hashesUse ++ direct.flatten ++
    (← [102, 103, 274].mapM tagged).flatten ++ (← line 2 3) ++ (← line 16 40)

end

end QuodSchemesTests.Support.RunHashes
