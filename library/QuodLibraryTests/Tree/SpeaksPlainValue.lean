module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at a transcript with a plain value that the decision reads and no query
does, against the compiled side of `QuodLibraryTests.Tree.Speaks`: the stage of
`QuodLibraryTests.Tree.Prover` with a flag after the handle and the position, which the hearer
puts true and the decision rejects where it is false, and a speaking group that gives the
transcript with a flag of its choice. -/

namespace QuodLibraryTests.Tree.SpeaksPlainValue

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

/-- The transcript: the handle, a position drawn and a flag. -/
def flagged : Ty := .tuple [vectorHandle, .bounded (.literal 3), .bool]

/-- The signature of the stage at that transcript. -/
def flaggedStage : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, flagged, ⟨[.ofKind vectorKey .query], []⟩⟩

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def flaggedSpoken : Ty := .tuple [flagged, Core.unit, .tuple []]

/-- A hearer that hears the handle, draws a position, and puts the flag true. -/
def flaggedHearer : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], flagged,
          ⟨[Core.coin.key, .ofKind vectorKey .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute .bool (.boolean true),
          .compute flagged (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the vector at the position drawn and rejects where the flag is
false. -/
def flaggedDecision : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, flagged], Core.unit, ⟨[.ofKind vectorKey .query], []⟩⟩
        body := .mk [
          .compute vectorHandle (.project 0 0),
          .compute (.bounded (.literal 3)) (.project 1 1),
          .op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [1, 0],
          .compute .bool (.project 3 2),
          .branch Core.unit .boolean 0 [
            .mk [.exit .reject, .compute Core.unit (.tuple [])] 0,
            .mk [.compute Core.unit (.tuple [])] 0]] 0 } 0 [] [] [] []

/-- A speaking group that says the witness, hears the coin, and gives the transcript with a
flag of its choice. -/
def flaggedSpeaker (flag : Bool) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], flaggedSpoken,
          ⟨[.ofKind vectorKey .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute .bool (.boolean flag),
          .compute flagged (.tuple [2, 1, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute flaggedSpoken (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

example : flaggedHearer.checked (jointAt 3) = true := by decide +kernel
example : flaggedDecision.checked (jointAt 3) = true := by decide +kernel
example : (flaggedSpeaker true).checked (jointAt 3) = true := by decide +kernel
example : (flaggedSpeaker false).checked (jointAt 3) = true := by decide +kernel

/-- The proof that the reader's prover gives on a vector at an offset of the line's hash, and
the verdict of the reader's verifier on it at the same offset. -/
def flaggedRun (speaker : Resolved) (offset : Nat) (vector : List Nat) :
    Option (List UInt8) × Option Bool :=
  let reader := providerReader 1 1 1 1 2
  let proof := proofOf I
    (reader.prover deployment [] flaggedStage flaggedHearer flaggedDecision speaker) offset vector
  (proof, proof.bind
    (verdictOn I (reader.verifier deployment [] flaggedStage flaggedHearer flaggedDecision)
      offset))

/-- The shape of a transcript: the name of its handle, its position and its flag. -/
def flaggedShape : Val I.carrier → List Nat
  | .tuple [.handle _ _ _ name, .nat position, .bool flag] => [name, position, flag.toNat]
  | _ => []

-- With the speaking group that gives the flag true, the code's proof is accepted, the compiled
-- side passes, and the program gives the transcript of the hearing.
example : (flaggedRun (flaggedSpeaker true) 0 [5, 9, 4]).2 = some true := by decide +kernel
example : compiledPasses flaggedHearer flaggedDecision (flaggedSpeaker true) [5, 9, 4] 0 =
    true := by
  decide +kernel
example : givesAt flaggedHearer flaggedDecision (flaggedSpeaker true) [5, 9, 4] 0 flaggedShape =
    true := by
  decide +kernel

-- **The control of the condition on what the program gives, at a plain value**: the speaking
-- group that gives the flag false says the same path, along which the hearing ends at the
-- transcript of the flag true. The compiled decision reads that transcript, and the compiled
-- prover opens the query that the decision asks at the view returned before it rejects: the
-- compiled side passes, at each coin. The code runs the decision on the view returned, which
-- rejects, and gives no proof. Only the condition excludes the case.
example : compiledPasses flaggedHearer flaggedDecision (flaggedSpeaker false) [5, 9, 4] 0 = true ∧
    compiledPasses flaggedHearer flaggedDecision (flaggedSpeaker false) [5, 9, 4] 1 = true ∧
    compiledPasses flaggedHearer flaggedDecision (flaggedSpeaker false) [5, 9, 4] 2 = true := by
  decide +kernel
example : flaggedRun (flaggedSpeaker false) 0 [5, 9, 4] = (none, none) := by decide +kernel
example : endsAt flaggedHearer flaggedDecision (flaggedSpeaker false) [5, 9, 4] 0 = true ∧
    givesAt flaggedHearer flaggedDecision (flaggedSpeaker false) [5, 9, 4] 0 flaggedShape =
      false := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksPlainValue
