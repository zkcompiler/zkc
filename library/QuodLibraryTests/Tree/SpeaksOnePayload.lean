module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at two commitments of one payload, each asked at a position of its own.

The stage hears a handle and draws a position, twice, and its decision asks the first handle at
the first position and the second handle at the second. The speaking group says the same
vector at both, so the two commitments are one root. The provider's answers are read at the
name of a handle, so the verifier needs the first position opened at the first name and the
second at the second; the prover's record keeps, at each handle, the positions asked at a
handle of the same root, so it opens both positions at both, and the verifier accepts. The
compiled side passes, and the program gives the transcript of the hearing.

The control of the openings: at one opening a handle the prover opens the first position at
both handles, the second handle's query finds no opening at its name, and the verifier
rejects; the decision then asks more at the label than the openings of the label, which the
condition that a transcript compiles excludes. -/

namespace QuodLibraryTests.Tree.SpeaksOnePayload

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

/-- The transcript of the stage: two handles, and the position drawn after each. -/
def transcriptBoth : Ty :=
  .tuple [vectorHandle, vectorHandle, .bounded (.literal 3), .bounded (.literal 3)]

/-- A hearer that hears a handle and draws a position, twice. -/
def hearerBoth : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcriptBoth,
          ⟨[Core.coin.key, .ofKind vectorKey .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute transcriptBoth (.tuple [3, 1, 2, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the first handle at the first position and the second handle at the
second. -/
def decisionBoth : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcriptBoth], Core.unit,
          ⟨[.ofKind vectorKey .query], []⟩⟩
        body := .mk [
          .compute vectorHandle (.project 0 0),
          .compute vectorHandle (.project 1 1),
          .compute (.bounded (.literal 3)) (.project 2 2),
          .compute (.bounded (.literal 3)) (.project 3 3),
          .op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [3, 1],
          .op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [3, 1],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def stageBoth : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, transcriptBoth, ⟨[.ofKind vectorKey .query], []⟩⟩

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def spokenBoth : Ty := .tuple [transcriptBoth, Core.unit, .tuple []]

/-- A speaking group that says the vector and hears a coin, twice, and gives the transcript. -/
def speakerBoth : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], spokenBoth,
          ⟨[.ofKind vectorKey .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [2],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute transcriptBoth (.tuple [3, 1, 2, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute spokenBoth (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- The proof that the reader's prover at two handles and a count of openings gives on a vector
at an offset of the line's hash, and the verdict of the reader's verifier on it. -/
def bothRun (openings offset : Nat) (vector : List Nat) : Option (List UInt8) × Option Bool :=
  let reader := providerReader 1 1 1 2 openings
  let proof := proofOf I (reader.prover deployment [] stageBoth hearerBoth decisionBoth
    speakerBoth) offset vector
  (proof, proof.bind (verdictOn I (reader.verifier deployment [] stageBoth hearerBoth
    decisionBoth) offset))

/-- The shape of a transcript of the stage: the names of its handles and its positions. -/
def shapeBoth : Val I.carrier → List Nat
  | .tuple [.handle _ _ _ first, .handle _ _ _ second, .nat one, .nat other] =>
    [first, second, one, other]
  | _ => []

-- The verifier and the prover that the reader gives are checked code.
example : ((providerReader 1 1 1 2 2).verifier deployment [] stageBoth hearerBoth
      decisionBoth).map (·.checked (jointAt 3)) = some true ∧
    ((providerReader 1 1 1 2 2).prover deployment [] stageBoth hearerBoth decisionBoth
      speakerBoth).map (·.checked (jointAt 3)) = some true := by
  decide +kernel

-- At the offset 0 the positions drawn are 2 and 0. The proof holds the one root twice, then
-- at each handle the opening of the position 2 and that of the position 0, and the verifier
-- accepts it: the first handle's query finds the position 2 at the first name and the second
-- handle's the position 0 at the second. **The control of the openings**: at one opening a
-- handle the proof opens the position 2 at both, and the verifier rejects.
example : bothRun 2 0 [5, 9, 4] =
      (some [2, 139, 1, 2, 139, 1, 4, 2, 4, 5, 35, 4, 0, 5, 10, 27, 4, 2, 4, 5, 35,
        4, 0, 5, 10, 27], some true) ∧
    bothRun 1 0 [5, 9, 4] =
      (some [2, 139, 1, 2, 139, 1, 4, 2, 4, 5, 35, 4, 2, 4, 5, 35], some false) := by
  decide +kernel

-- The compiled side passes, and the program gives the transcript of the hearing.
example : compiledPasses hearerBoth decisionBoth speakerBoth [5, 9, 4] 1 = true := by
  decide +kernel
example : givesAt hearerBoth decisionBoth speakerBoth [5, 9, 4] 1 shapeBoth = true ∧
    endsAt hearerBoth decisionBoth speakerBoth [5, 9, 4] 1 = true := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksOnePayload
