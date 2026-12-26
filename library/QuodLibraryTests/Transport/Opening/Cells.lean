module

public import QuodLibraryTests.Transport.Opening.CoinFirst

/-! The cells of the line that an honest run of the two wrappers in hand asks, at the tree.

The sender is run at the fixed functions of the tests, and then the verifier on the sender's proof.
A run notes the cells of the line that it asks, and each is taken once (`asked`). A cell is written
of the root, the input, which is the tag and the claim, and the chunks heard before the coin
(`cellOf`).

**One cell a block.** Around the stage's programs the sender asks one cell, that of the chunk of the
commitment. Around the programs that draw before they hear it is the cell of no chunk. Around
programs of two blocks (`hearerTwo`, `speakerTwo`), which draw after a commitment and again after a
natural, the sender asks two, the second at both chunks. In each run the verifier accepts, and asks
no cell that the sender did not.

**Controls.** At another tag, and at a vector of another root, the cells are others; the cells of
two vectors of one root are the same. -/

namespace QuodLibraryTests.Transport.Opening.Cells

open Quod.Datum Demonstrandum
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt decisionAt spokenAt transcriptAt vectorAt vectorHandle
  vectorUse runNoted)
open QuodLibraryTests.FixedRun (linesOf)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.OwnHandles (program position)
open QuodLibraryTests.Commitment.Premises

@[expose] public section

/-! ## The cells that a run asks -/

/-- The cell of the line at the root of the stage, at a tag, the claim and the chunks heard. -/
def cellOf (tag : List UInt8) (heard : List (List UInt8)) : List UInt8 :=
  addressCell Run.root.data.toList (lineInput J 0 [] claim ⟨tag.toArray⟩ ()) heard

/-- The cells of the line that an honest run at an offset asks of a tag and a vector, each once and
in order: those after the sender, and those after the verifier on its proof. None where the sender
gives no bytes, or where the verifier does not accept. -/
def asked (sender verifier : Resolved) (offset : Nat) (tag : List UInt8) (vector : List Nat) :
    Option (List (List UInt8) × List (List UInt8)) :=
  let sent := (runNoted J offset (meaning J sender [] [.bytes ⟨tag.toArray⟩, .tuple [],
    .sequence (vector.map Val.nat).toArray])).run []
  match sent.1 with
  | .ok (.bytes proof) =>
    let checked := (runNoted J offset
      (meaning J verifier [] [.bytes ⟨tag.toArray⟩, .tuple [], .bytes proof])).run sent.2
    match checked.1 with
    | .ok _ => some ((linesOf sent.2).eraseDups, (linesOf checked.2).eraseDups)
    | .error _ => none
  | _ => none

/-- The cells of the chunks heard before each block, asked by the sender, and no other by the
verifier. -/
def only (tag : List UInt8) (blocks : List (List (List UInt8))) :
    Option (List (List UInt8) × List (List UInt8)) :=
  some (blocks.map (cellOf tag), blocks.map (cellOf tag))

/-! ## One block -/

/-- The cells of an honest run around the stage's programs. -/
def stage : Nat → List UInt8 → List Nat → Option (List (List UInt8) × List (List UInt8)) :=
  asked (senderAt Run.uses Tree.reader) (verifierAt Run.uses Tree.reader)

-- At three offsets, the one cell of the chunk of the root 135.
example : (List.range 3).map (stage · [] [5, 9, 4]) =
    List.replicate 3 (only [] [[[135, 1]]]) := by decide +kernel
-- Around the programs that draw before they hear, the one cell of no chunk.
example : (List.range 3).map (asked (CoinFirst.sender Run.uses Tree.reader)
    (CoinFirst.verifier Run.uses Tree.reader) · [] [5, 9, 4]) =
      List.replicate 3 (only [] [[]]) := by decide +kernel

-- At another tag the cell is another, and so it is at the root 147. The vectors 5, 9, 4 and
-- 4, 12, 4 have one root and ask one cell.
example : stage 2 [1] [5, 9, 4] = only [1] [[[135, 1]]] ∧ cellOf [1] [[135, 1]] ≠
    cellOf [] [[135, 1]] := by decide +kernel
example : stage 2 [] [5, 9, 8] = only [] [[[147, 1]]] ∧ cellOf [] [[147, 1]] ≠
    cellOf [] [[135, 1]] := by decide +kernel
example : stage 2 [] [4, 12, 4] = stage 2 [] [5, 9, 4] := by decide +kernel

/-! ## Two blocks -/

/-- A hearer of two blocks: it hears the handle of a vector and draws a position, then hears a
natural and draws the position of its transcript. -/
def hearerTwo : Resolved :=
  program [] [Core.unit] (transcriptAt 3)
      [Core.coin.key, Core.receive.key, .ofKind vectorUse .receive] [
    .op vectorHandle (.ofKind vectorUse .receive) ⟨[], []⟩ [],
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .op .nat Core.receive.key ⟨[], [.nat]⟩ [],
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .compute (transcriptAt 3) (.tuple [3, 0])]

/-- The speaking group of the two blocks: it says its vector and hears a position, then says the
natural six and hears the position of its transcript. -/
def speakerTwo : Resolved :=
  program [] [Core.unit, vectorAt 3] (spokenAt 3)
      [.ofKind vectorUse .send, Core.getCoin.key, Core.send.key] [
    .op vectorHandle (.ofKind vectorUse .send) ⟨[], []⟩ [0],
    .op position Core.getCoin.key ⟨[], [position]⟩ [],
    .compute .nat (.natural (.literal 6)),
    .op (.tuple []) Core.send.key ⟨[], [.nat]⟩ [0],
    .op position Core.getCoin.key ⟨[], [position]⟩ [],
    .compute (transcriptAt 3) (.tuple [4, 0]),
    .compute Core.unit (.tuple []),
    .compute (.tuple []) (.tuple []),
    .compute (spokenAt 3) (.tuple [2, 1, 0])]

/-- The verifier in hand at the tree, around the hearer of two blocks. -/
def verifierTwo : Resolved :=
  verifierInHand (jointAt 3) Run.uses Run.root 0 1 1 hearerTwo (decisionAt 3 2) Tree.reader 0
    verifierTypes

/-- The sender in hand at the tree, around the speaking group of two blocks. -/
def senderTwo : Resolved :=
  senderInHand (jointAt 3) Run.uses [] Run.root 0 1 1 speakerTwo (decisionAt 3 2) Tree.reader 0 []
    senderTypes

example : [verifierTwo, senderTwo].map (·.checked (jointAt 3)) = [true, true] := by decide +kernel

-- The proof has the chunk of the natural after that of the root, and the position opened is that of
-- the second block.
example : proofOf senderTwo 2 [5, 9, 4] =
    some [2, 135, 1, 1, 6, 3, 5, 10, 23, 3, 5, 10, 23] := by decide +kernel
-- At three offsets, the two cells: that of the chunk of the root, and that of both chunks.
example : (List.range 3).map (asked senderTwo verifierTwo · [] [5, 9, 4]) =
    List.replicate 3 (only [] [[[135, 1]], [[135, 1], [6]]]) := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Cells
