module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at two commitments of one root, against the compiled side of
`QuodLibraryTests.Tree.Speaks`. The answers of the provider and the theory's table are read at
the name of a handle, so two commitments of one root are answered each from its own openings.

**Two payloads of one root.** Under the fixed functions the vectors 5, 9, 4 and 4, 12, 4 have
one root. The speaking group says the first and then the second, the hearer gives the second
handle, and the decision asks it at the position drawn, twice. The prover opens the position
at the second handle from the vector said there, and the position zero at the first, which no
query asked, so the openings at the second name hold the leaf of the second vector, where the
two vectors differ, and the verifier accepts; the compiled side passes and the program gives the
transcript of the hearing.

**One payload said twice, each handle asked at a position of its own.** The stage hears a
handle and draws a position, twice, and its decision asks the first handle at the first
position and the second handle at the second. The verifier needs the first position opened at
the first name and the second at the second; the prover's record keeps, at each handle, the
positions asked at its name, so it opens at each handle the position asked there, and the
verifier accepts, at two openings a handle and at one. The compiled side passes, and the
program gives the transcript of the hearing.

The control of the openings: a decision that asks the first handle at both positions asks it
twice, more than its one opening, and at one opening a handle the prover's record refuses the
second query, so the prover gives no proof. The stage's decision asks two queries at the label,
more than the one opening of the label, which the condition that a transcript compiles
excludes. -/

namespace QuodLibraryTests.Tree.SpeaksOneRoot

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

/-! ## Two payloads of one root -/

/-- A hearer that hears two handles and draws a position, and gives the second handle. -/
def hearerSecond : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcriptAt 3,
          ⟨[Core.coin.key, .ofKind vectorKey .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [1, 0])] 0 } 0 [] [] [] []

/-- A speaking group that says the witness and then the vector of 4, 12 and 4, hears the coin,
and gives the transcript of the second handle. -/
def speakerCollide : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], spokenAt 3,
          ⟨[.ofKind vectorKey .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [0],
          .compute .nat (.natural (.literal 4)),
          .compute .nat (.natural (.literal 12)),
          .compute (vectorAt 3) (.sequence [1, 0, 1]),
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [1, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (spokenAt 3) (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

-- At the witness 5, 9, 4 the two roots said are the one digest 139. At the offset 2 the
-- position drawn is 0: the openings at the first handle hold the leaf 5 and those at the
-- second the leaf 4, of the second vector, and the verifier accepts. At the offset 0 the
-- position is 1: the openings at the second handle hold the leaf 12, and those at the first,
-- which no query asked, the position zero. At the witness 5, 9, 5 the roots are two, and the
-- openings are as at one root: each handle is opened at the positions asked at its name,
-- whatever the roots, the first at the position zero.
example : codeRun 2 hearerSecond (decisionAt 3 2) speakerCollide 2 [5, 9, 4] =
      (some [2, 139, 1, 2, 139, 1, 4, 0, 5, 10, 27, 4, 0, 5, 10, 27, 4, 0, 4, 13, 27,
        4, 0, 4, 13, 27], some true) ∧
    codeRun 2 hearerSecond (decisionAt 3 2) speakerCollide 0 [5, 9, 4] =
      (some [2, 139, 1, 2, 139, 1, 4, 0, 5, 10, 27, 4, 0, 5, 10, 27, 4, 1, 12, 5, 27,
        4, 1, 12, 5, 27], some true) ∧
    codeRun 2 hearerSecond (decisionAt 3 2) speakerCollide 2 [5, 9, 5] =
      (some [2, 143, 1, 2, 139, 1, 4, 0, 5, 10, 31, 4, 0, 5, 10, 31, 4, 1, 12, 5, 27,
        4, 1, 12, 5, 27], some true) := by
  decide +kernel

-- The compiled side passes at the positions where the two vectors differ, and the program
-- gives the transcript of the hearing.
example : compiledPasses hearerSecond (decisionAt 3 2) speakerCollide [5, 9, 4] 0 = true ∧
    compiledPasses hearerSecond (decisionAt 3 2) speakerCollide [5, 9, 4] 1 = true := by
  decide +kernel
example : givesAt hearerSecond (decisionAt 3 2) speakerCollide [5, 9, 4] 0 = true ∧
    endsAt hearerSecond (decisionAt 3 2) speakerCollide [5, 9, 4] 0 = true := by
  decide +kernel

/-! ## One payload said twice -/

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

/-- A decision that asks the first handle at the first position and then at the second. -/
def decisionFirst : Resolved :=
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
          .op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [4, 1],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The proof that the reader's prover at two handles and a count of openings gives on a vector
at an offset of the line's hash, at a decision, and the verdict of the reader's verifier on
it. -/
def runWith (decision : Resolved) (openings offset : Nat) (vector : List Nat) :
    Option (List UInt8) × Option Bool :=
  let reader := providerReader 1 1 1 2 openings
  let proof := proofOf I (reader.prover deployment [] stageBoth hearerBoth decision
    speakerBoth) offset vector
  (proof, proof.bind (verdictOn I (reader.verifier deployment [] stageBoth hearerBoth
    decision) offset))

/-- The proof and the verdict at the decision that asks each handle at a position of its own. -/
def bothRun (openings offset : Nat) (vector : List Nat) : Option (List UInt8) × Option Bool :=
  runWith decisionBoth openings offset vector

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

-- At the witness 5, 9, 4, whose root is 139, and the offset 2 the positions drawn are 2 and 0.
-- The proof holds the one root twice, then at the first handle the opening of the position 2
-- and at the second that of the position 0, each followed by the position zero, which fills
-- the openings that no query asked; the verifier accepts it: the first handle's query finds
-- the position 2 at the first name and the second handle's the position 0 at the second. At one
-- opening a handle the two positions drawn are one at each offset below 91; at the offset 92,
-- where they are 1 and 2, each handle holds the position asked at its name, and the verifier
-- accepts. **The control of the openings**: at one opening a handle, the decision that asks the
-- first handle twice gets no proof.
example : bothRun 2 2 [5, 9, 4] =
      (some [2, 139, 1, 2, 139, 1, 4, 2, 4, 5, 35, 4, 0, 5, 10, 27, 4, 0, 5, 10, 27,
        4, 0, 5, 10, 27], some true) ∧
    bothRun 1 92 [5, 9, 4] =
      (some [2, 139, 1, 2, 139, 1, 4, 1, 9, 6, 27, 4, 2, 4, 5, 35], some true) ∧
    runWith decisionFirst 1 1 [5, 9, 4] = (none, none) := by
  decide +kernel

-- The compiled side passes, and the program gives the transcript of the hearing.
example : compiledPasses hearerBoth decisionBoth speakerBoth [5, 9, 4] 1 = true := by
  decide +kernel
example : givesAt hearerBoth decisionBoth speakerBoth [5, 9, 4] 1 shapeBoth = true ∧
    endsAt hearerBoth decisionBoth speakerBoth [5, 9, 4] 1 = true := by
  decide +kernel

-- The decision asks two queries at the label, at the transcript of the two commitments: more
-- than one opening of the label, within two.
example : ((P.askedAt (namesAt hearerBoth decisionBoth) ()
    (.tuple [.handle vectorKey [] [] 0, .handle vectorKey [] [] 1, .nat 2, .nat 0],
      [⟨vectorLabel, ((), leavesOf [5, 9, 4])⟩, ⟨vectorLabel, ((), leavesOf [5, 9, 4])⟩])).countP
    fun query => decide (query.1 = vectorLabel)) = 2 := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksOneRoot
