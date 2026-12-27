module

public import QuodLibrary.HashTree.Check
public import QuodLibrary.Transport.Spec
public import Quod.Datum.Check.Code
public import Demonstrandum.Semantics.Spec.Eval
public import DemonstrandumTests.Support.Unwritten
public import QuodLibraryTests.Support.FixedRun

/-! A stage at a kind of vectors, and a run of a process with no probability.

The stage is at a kind of vectors of naturals of a length (`vectorOf`), in the vocabulary of the
line's unit, the tree's unit at one byte under the key of the use of the kind (`vectorUse`), and the
kind (`jointAt`). Its programs are a hearer that hears the handle of a vector and draws a position
(`hearerAt`), a decision that asks the vector at the position drawn a number of times
(`decisionAt`), and a speaking group, written by hand, that says its witness, a vector, as the
kind's oracle message, hears the coin and gives the transcript (`speakerAt`).

A run with no probability (`runNoted`, and `runFixed` for its outcome alone) is that of
`QuodLibraryTests.FixedRun` at these widths: the fixed functions of the tests are in place of the
line's hash and of the tree's two hashes under the key of the use. The library of the run
(`libraryAt`, and `library` at the kind of three) has the line's unit and the tree's, whose digests
are the one type that it supplies (`digests`). With formats that read nothing it is a control
(`unread`). -/

namespace QuodLibraryTests.VectorStage

open Quod.Datum QuodLibrary.HashTree Demonstrandum
open QuodLibraryTests.FixedRun (Asked commitmentHashes run)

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

/-- The declarations of the line's unit, of the tree's unit at one byte under the key of the use of
the kind, and the kind. -/
def jointAt (length : Nat) : Vocabulary :=
  ⟨[(names vectorUse).declared],
    QuodLibrary.Transport.slot :: QuodLibrary.Transport.chunked :: (names vectorUse).functions 1,
    [QuodLibrary.Transport.hash 1 1, leafHash vectorUse 1, nodeHash vectorUse 1],
    [vectorOf length]⟩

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

/-- The digests of one byte that the tree's unit supplies under the key of the use. -/
def digests : SuppliedType := QuodLibrary.Digest.supplied (names vectorUse) 1

/-- The library of the line's unit and of the tree's, at the kind of a length at which the
vocabulary passes its checks. -/
def libraryAt (length : Nat) (checked : (jointAt length).check = .ok ()) :
    Library (jointAt length) where
  checked := checked
  carrier := SuppliedType.carriers [digests]
  inhabited := SuppliedType.inhabited_carriers [digests]
  units := [QuodLibrary.Transport.entry _ 1 1, entry _ vectorUse 1 rfl]
  equal := SuppliedType.equals [digests]
  formats := SuppliedType.formats [digests]
  readers := ReadersAligned.of_check checked
  supplied := rfl

/-- The library at the kind of three. -/
def library : Library (jointAt 3) := libraryAt 3 (by decide +kernel)

/-- The same library with formats that read nothing. -/
def unread : Library (jointAt 3) := { library with formats := DemonstrandumTests.unwritten _ }

variable {v : Vocabulary} (J : Interpretation v)

/-- A process run at an offset of the line's hash, noting what it asks: a slot and a digest are of
one byte, and a seed is of one slot. -/
def runNoted (offset : Nat) {α : Type} (p : Process J α) : StateM (List Asked) (Except Ending α) :=
  run (commitmentHashes J vectorUse 1 1 1 offset) p

/-- The outcome of a process run at an offset of the line's hash, from nothing noted. -/
def runFixed (offset : Nat) {α : Type} (p : Process J α) : Except Ending α :=
  ((runNoted J offset p).run []).1

end

end QuodLibraryTests.VectorStage
