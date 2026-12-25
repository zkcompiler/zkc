module

public import QuodLibrary.Tree.Spec
public import QuodLibrary.HashTree.Check
public import Demonstrandum.Theory.Provider.Tree
public import QuodLibrary.Transport.Spec
public import Quod.Datum.Check.Code
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Function
public import DemonstrandumTests.Support.Unwritten
public import QuodLibraryTests.Support.Line

/-! A stage at a kind of vectors, and a run of a process with no probability.

The stage is at a kind of vectors of naturals of a length (`vectorOf`), in the vocabulary of the
line's unit, the tree's unit at one byte and the kind (`jointAt`); the tree's hashes are declared
under the tree's own keys and under the key of the use of the kind (`vectorUse`). Its programs
are a hearer that hears the handle of a vector and draws a position (`hearerAt`), a decision that
asks the vector at the position drawn a number of times (`decisionAt`), and a speaking group,
written by hand, that says its witness, a vector, as the kind's oracle message, hears the coin and
gives the transcript (`speakerAt`).

A run with no probability (`runFixed`, from what earlier runs left `runCached`): a handler answers
the line's hash by the fixed function of the tests (`QuodLibraryTests.cellByte`), whose coins do not
depend on the root; the hash of a leaf by one more than the sum of its bytes, and of a node by three
times the left byte, the right byte and seven, under each of these keys and under the key of a kind
`entries` of another stage (`isLeaf`, `isNode`); an exit ends the run. The library of the run
(`library`, at the kind of three) is that of the line's unit and of the tree's unit with its
reader. -/

namespace QuodLibraryTests.VectorStage

open Quod.Datum QuodLibrary.HashTree Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## The stage -/

/-- A kind of vectors of naturals of a length, asked at a position below it. -/
def vectorOf (length : Nat) : KindDecl where
  key := key% "vector"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal length)
  index := .bounded (.literal length)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal length], [.nat]⟩

/-- The key of the use of the kind: the kind's. -/
def vectorUse : Key := key% "vector"

/-- Whether an operation is a hash of a leaf: under the tree's own key, or under the key of the use
of the stage or of a kind `entries`. -/
abbrev isLeaf (key : OperationKey) : Prop :=
  key = (QuodLibrary.Tree.leafHash 1).key ∨ key = (leafHash vectorUse 1).key ∨
    key = (leafHash (key% "entries") 1).key

/-- Whether an operation is a hash of a node: under the tree's own key, or under the key of the use
of the stage or of a kind `entries`. -/
abbrev isNode (key : OperationKey) : Prop :=
  key = (QuodLibrary.Tree.nodeHash 1).key ∨ key = (nodeHash vectorUse 1).key ∨
    key = (nodeHash (key% "entries") 1).key

/-- The declarations of the line's unit, of the tree's unit at one byte under its own keys and
under the key of the use of the kind, and the kind. -/
def jointAt (length : Nat) : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.slot, QuodLibrary.Transport.chunked],
    [QuodLibrary.Transport.hash 1 1, QuodLibrary.Tree.leafHash 1, QuodLibrary.Tree.nodeHash 1,
      leafHash vectorUse 1, nodeHash vectorUse 1], [vectorOf length]⟩

/-- A handle of the kind. -/
def vectorHandle : Ty := .handle (key% "vector") [] []

/-- The transcript of the stage: the handle and a position drawn. -/
def transcriptAt (length : Nat) : Ty := .tuple [vectorHandle, .bounded (.literal length)]

/-- A hearer that hears the handle of a vector and draws a position. -/
def hearerAt (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcriptAt length,
          ⟨[Core.coin.key, .ofKind (key% "vector") .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal length)) Core.coin.key ⟨[], [.bounded (.literal length)]⟩ [],
          .compute (transcriptAt length) (.tuple [1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the vector at the position drawn, `asks` times. -/
def decisionAt (length asks : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcriptAt length], Core.unit,
          ⟨[.ofKind (key% "vector") .query], []⟩⟩
        body := .mk ([
          .compute vectorHandle (.project 0 0),
          .compute (.bounded (.literal length)) (.project 1 1)] ++
          (List.range asks).map (fun asked =>
            .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [asked + 1, asked]) ++
          [.compute Core.unit (.tuple [])]) 0 } 0 [] [] [] []

/-- The witness: a vector of naturals. -/
def vectorAt (length : Nat) : Ty := .sequence .nat (.literal length)

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def spokenAt (length : Nat) : Ty := .tuple [transcriptAt length, Core.unit, .tuple []]

/-- The speaking group's program: of the claim and a vector, it says the vector as the kind's
oracle message, hears the coin, and gives the transcript. -/
def speakerAt (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt length], spokenAt length,
          ⟨[.ofKind (key% "vector") .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal length)) Core.getCoin.key ⟨[], [.bounded (.literal length)]⟩
            [],
          .compute (transcriptAt length) (.tuple [1, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (spokenAt length) (.tuple [2, 1, 0])] 0 } 0 [] [] [] []


/-! ## A run with no probability -/

/-- The library of the line's unit and of the tree's unit with its reader, at the kind of
three. -/
def library : Library (jointAt 3) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, QuodLibrary.Tree.entryWithReader _ 1 1 1 1 2]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

variable {v : Vocabulary} (J : Interpretation v)

/-- A digest of one byte in the universal form. -/
def oneByte (byte : Nat) : Val J.carrier := .sequence #[.nat byte]

/-- The sum of bytes from an offset, below 256. -/
def byteSum (offset : Nat) (bytes : List UInt8) : Nat :=
  (bytes.foldl (fun sum byte => sum + byte.toNat) offset) % 256

/-- A digest of one byte. -/
def digestOf (byte : Nat) : Digest 1 := fun _ => ⟨byte % 256, Nat.mod_lt _ (by decide)⟩

/-- The fixed functions as the theory's hash: of a leaf, one more than the sum of its bytes; of
a node, three times the left byte, the right byte and seven. -/
def fixedHash : QueryImpl (TreeHash ByteArray (Digest 1)) Id := ⟨fun asked =>
  match asked with
  | .inl bytes => digestOf (byteSum 1 bytes.data.toList)
  | .inr (left, right) => digestOf (3 * (left 0).val + (right 0).val + 7)⟩

/-- The fixed functions at an operation, the reply in the universal form: the line's hash at a
line, of a number of slots of one byte, is the seed whose slot at each place has the byte of the
cell at the offset and the place (`cellByte`); the hash of a leaf is one more than the sum
of its bytes, and of a node three times the left byte, the right byte and seven; none for any
other operation. -/
def answer (offset : Nat) (operation : Operation J) (capacity : Nat := 1) :
    Option (El J.carrier operation.reply) :=
  if operation.declaration.key = (QuodLibrary.Transport.hash 1 capacity).key then
    match encodeAll J.carrier _ operation.arguments with
    | [.bytes line] => decode J.carrier operation.reply
        (.sequence (Array.ofFn (n := capacity) fun place =>
          .sequence #[.nat (cellByte (offset + place.val) line.data.toList)]))
    | _ => none
  else if isLeaf operation.declaration.key then
    match encodeAll J.carrier _ operation.arguments with
    | [.bytes bytes] => decode J.carrier operation.reply (oneByte J (byteSum 1 bytes.data.toList))
    | _ => none
  else if isNode operation.declaration.key then
    match encodeAll J.carrier _ operation.arguments with
    | [.sequence left, .sequence right] =>
      match left.toList, right.toList with
      | [.nat left], [.nat right] =>
        decode J.carrier operation.reply (oneByte J ((3 * left + right + 7) % 256))
      | _, _ => none
    | _ => none
  else none

/-- What a run leaves: the cells of the line asked, each with the byte of its seed, and the
queries of the tree's hash, a leaf or a node each. -/
abbrev Caches := List (List UInt8 × Nat) × List String

/-- A process run against the fixed functions at an offset of the line's hash and a number of
slots of a line, from what earlier runs left; a cell already asked is not asked again. An exit
ends the run as its outcome, and any other operation is a fault. -/
def runCached (offset : Nat) {α : Type} (p : Process J α) (start : Caches)
    (capacity : Nat := 1) : Except Ending α × Caches :=
  OracleComp.construct (C := fun _ => Caches → Except Ending α × Caches)
    (fun value caches => (.ok value, caches))
    (fun node _ after caches =>
      match node, after with
      | .inl operation, after =>
        match answer J offset operation capacity with
        | some reply =>
          let caches' :=
            if operation.declaration.key = (QuodLibrary.Transport.hash 1 capacity).key then
              match encodeAll J.carrier _ operation.arguments with
              | [.bytes line] =>
                let cell := line.data.toList
                if caches.1.any (·.1 == cell) then caches
                else (caches.1 ++ [(cell, cellByte offset cell)], caches.2)
              | _ => caches
            else
              let tag := if isLeaf operation.declaration.key then "leaf" else "node"
              (caches.1, caches.2 ++ [tag])
          after reply caches'
        | none => (.error .fault, caches)
      | .inr which, _ => (.error which, caches)) p start

/-- A process run against the fixed functions, from nothing asked: the outcome of `runCached`. -/
def runFixed (offset : Nat) {α : Type} (p : Process J α) : Except Ending α :=
  (runCached J offset p ([], [])).1

end

end QuodLibraryTests.VectorStage
