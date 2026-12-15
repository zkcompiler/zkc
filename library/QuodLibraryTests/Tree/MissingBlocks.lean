module

import QuodLibraryTests.Tree.Missing

/-! What an honest run that does not accept leaves at a stage of two blocks, under the fixed
functions of `QuodLibraryTests.Tree.Prover`: a hearer that receives the vector's handle, draws a
coin below three, receives a natural and draws a coin below three. A miss in the first block
leaves one cell of the line, the start of that block, with the missing seed, and the second
block's cell is never asked; a miss in the second leaves two cells, the second missing. The new
cells are at most one a block, as the law of the prover's code says
(`QuodLibrary.Tree.TreeProverLaw`). -/

namespace QuodLibraryTests.Tree.MissingBlocks

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Missing

/-- A hearer of two blocks: it receives the vector's handle, draws a coin below three,
receives a natural and draws a coin below three. -/
def hearerTwoBlocks : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcriptAt 3,
          ⟨[Core.coin.key, Core.receive.key, .ofKind (key% "vector") .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .op .nat Core.receive.key ⟨[], [.nat]⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [3, 0])] 0 } 0 [] [] [] []

/-- The speaking group of the two blocks: it sends the vector, hears the coin, sends zero and
hears the coin. -/
def speakerTwoBlocks : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], spokenAt 3,
          ⟨[.ofKind (key% "vector") .send, Core.getCoin.key, Core.send.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute .nat (.natural (.literal 0)),
          .op (.tuple []) Core.send.key ⟨[], [.nat]⟩ [0],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [4, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (spokenAt 3) (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- The verifier and the prover that the reader gives at the two blocks. -/
def twoVerify : Option Resolved :=
  reader.verifier deployment [] (stageAt 3) hearerTwoBlocks (decisionAt 3 2)
def twoProve : Option Resolved :=
  reader.prover deployment [] (stageAt 3) hearerTwoBlocks (decisionAt 3 2) speakerTwoBlocks

/-! ## Two blocks -/

example : outline (honestWith twoProve twoVerify 2 [5, 9, 4] ([], [])) =
    some (false, 1, 1, [true], 7) := by
  decide +kernel

example : outline (honestWith twoProve twoVerify 3 [5, 9, 4] ([], [])) =
    some (false, 2, 2, [false, true], 7) := by
  decide +kernel

end QuodLibraryTests.Tree.MissingBlocks
