module

public import QuodLibraryTests.Tree.Prover
import DemonstrandumTests.Support.KernelRfl

/-! The prover's programs of the tree (`QuodLibrary.Tree.treeProverPrograms`): checked, counted
and run.

The three programs pass their checks at a length that is a power of two and at one that is not,
and are checked code in the unit's declarations. The two functions that they call have their
meanings: the place of the sibling of a position at a level, and a position as a natural.

The number of statements: what is kept, at the lengths 2, 8 and 2 ^ 20, is 28, 60 and 332
statements, sixteen more for each level of the tree; the root is 2 at each; and the openings at
two openings a handle are 23, 39 and 175, eight more for each level. The length is a literal in
them and no statement is repeated for it.

A stage of two handles: a hearer that hears the handle of a vector and draws a position, twice;
a decision that asks the first handle at the first position and the second at the second; and a
speaking group that says the two vectors of its witness, each followed by its coin. The reader at
two handles and two openings of each gives a prover in hand at the stages of the lengths five and
eight, which is checked code. A run with no probability, against the fixed functions of
`QuodLibraryTests.Tree.Prover` at a library of the kind of each length: the prover's proof is the
two roots, then at each handle the opening of the position asked there and the opening of the
position zero, and the verifier in hand accepts it. The control, at each length: the same proof
with one sibling of the first opening changed is rejected, since its path does not climb to the
root. -/

namespace QuodLibraryTests.Tree.Programs

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover

@[expose] public section

/-! ## The programs, checked -/

example : (keepDef 0 1 5).check = .ok () ∧ (rootDef 1 5).check = .ok () ∧
    (openAskedDef 1 5 2).check = .ok () := by
  decide +kernel
example : (keepDef 0 1 8).check = .ok () ∧ (rootDef 1 8).check = .ok () ∧
    (openAskedDef 1 8 2).check = .ok () := by
  decide +kernel
example : (keepAt 0 1 .nat 5).checked (unitVocabulary 1) = true ∧
    (rootAt 1 5).checked (unitVocabulary 1) = true ∧
    (openAskedAt 1 .nat 5 2).checked (unitVocabulary 1) = true := by
  decide +kernel

-- The place of the sibling of the position 5 at the level 1 is 3, the other half of 2 there;
-- the position 3 below 5 is the natural 3.
example : library.interpretation.apply siblingPlace.key ⟨[], []⟩ [.nat 5, .nat 1] =
    .ok (.nat 3) := by
  kernel_rfl
example : library.interpretation.apply positionNatural.key ⟨[5], []⟩ [.nat 3] = .ok (.nat 3) := by
  kernel_rfl

/-! ## The number of statements -/

mutual

/-- The statements of a statement: itself and those of the bodies that it holds. -/
def statementCount : Statement → Nat
  | .compute _ _ | .call _ _ _ _ | .op _ _ _ _ | .exit _ => 1
  | .branch _ _ _ arms => 1 + bodiesCount arms
  | .loop _ _ _ _ _ _ body => 1 + bodyCount body
  | .search _ _ _ _ _ _ body => 1 + bodyCount body
  | .run _ body _ _ _ _ => 1 + bodyCount body
termination_by structural statement => statement

/-- The statements of a body, nested ones included. -/
def bodyCount : Body → Nat
  | .mk statements _ => statementsCount statements
termination_by structural body => body

/-- The statements of a list of statements, nested ones included. -/
def statementsCount : List Statement → Nat
  | [] => 0
  | statement :: rest => statementCount statement + statementsCount rest
termination_by structural statements => statements

/-- The statements of a list of bodies, nested ones included. -/
def bodiesCount : List Body → Nat
  | [] => 0
  | body :: rest => bodyCount body + bodiesCount rest
termination_by structural bodies => bodies

end

/-- **What is kept is 28, 60 and 332 statements at the lengths 2, 8 and 2 ^ 20**: twelve and
sixteen for each of the depths 1, 3 and 20. -/
theorem keep_count : (bodyCount (keepDef 0 1 2).body, bodyCount (keepDef 0 1 8).body,
    bodyCount (keepDef 0 1 (2 ^ 20)).body) = (28, 60, 332) := by
  decide +kernel

/-- The root is two statements at each of those lengths. -/
theorem root_count : (bodyCount (rootDef 1 2).body, bodyCount (rootDef 1 8).body,
    bodyCount (rootDef 1 (2 ^ 20)).body) = (2, 2, 2) := by
  decide +kernel

/-- **The openings are 23, 39 and 175 statements at those lengths**, at two openings: fifteen
and eight for each level. -/
theorem openAsked_count : (bodyCount (openAskedDef 1 2 2).body,
    bodyCount (openAskedDef 1 8 2).body, bodyCount (openAskedDef 1 (2 ^ 20) 2).body) =
    (23, 39, 175) := by
  decide +kernel

/-! ## A stage of two handles -/

/-- The transcript of the stage: two handles and the position drawn after each. -/
def pairTranscript (length : Nat) : Ty :=
  .tuple [vectorHandle, vectorHandle, .bounded (.literal length), .bounded (.literal length)]

/-- A hearer that hears the handle of a vector and draws a position, twice. -/
def pairHearer (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], pairTranscript length,
          ⟨[Core.coin.key, .ofKind (key% "vector") .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal length)) Core.coin.key ⟨[], [.bounded (.literal length)]⟩ [],
          .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal length)) Core.coin.key ⟨[], [.bounded (.literal length)]⟩ [],
          .compute (pairTranscript length) (.tuple [3, 1, 2, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the first handle at the first position and the second handle at the
second. -/
def pairDecision (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pairTranscript length], Core.unit,
          ⟨[.ofKind (key% "vector") .query], []⟩⟩
        body := .mk [
          .compute vectorHandle (.project 0 0),
          .compute vectorHandle (.project 1 1),
          .compute (.bounded (.literal length)) (.project 2 2),
          .compute (.bounded (.literal length)) (.project 3 3),
          .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [3, 1],
          .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [3, 1],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def pairStage (length : Nat) : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, pairTranscript length, ⟨[.ofKind (key% "vector") .query], []⟩⟩

/-- The witness: two vectors of naturals. -/
def pairWitness (length : Nat) : Ty := .tuple [vectorAt length, vectorAt length]

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def pairSpoken (length : Nat) : Ty := .tuple [pairTranscript length, Core.unit, .tuple []]

/-- The speaking group's program: of the claim and two vectors, it says the first as the kind's
oracle message and hears a coin, then the second likewise, and gives the transcript. -/
def pairSpeaker (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pairWitness length], pairSpoken length,
          ⟨[.ofKind (key% "vector") .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .compute (vectorAt length) (.project 0 0),
          .compute (vectorAt length) (.project 1 1),
          .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [1],
          .op (.bounded (.literal length)) Core.getCoin.key ⟨[], [.bounded (.literal length)]⟩
            [],
          .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [2],
          .op (.bounded (.literal length)) Core.getCoin.key ⟨[], [.bounded (.literal length)]⟩
            [],
          .compute (pairTranscript length) (.tuple [3, 1, 2, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (pairSpoken length) (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- The reader at a slot of one byte, one slot, digests of one byte, at most two handles and two
openings of each. -/
def pairReader : DeploymentReader := providerReader 1 1 1 2 2

/-- The verifier that the reader gives at the stage of a length. -/
def pairVerifier (length : Nat) : Option Resolved :=
  pairReader.verifier deployment [] (pairStage length) (pairHearer length) (pairDecision length)

/-- The prover that the reader gives at the stage of a length: the prover in hand. -/
def pairProver (length : Nat) : Option Resolved :=
  pairReader.prover deployment [] (pairStage length) (pairHearer length) (pairDecision length)
    (pairSpeaker length)

-- The reader's prover is the prover in hand of the tree, and it and the verifier are checked
-- code.
example : pairProver 5 = proverInHand [] 0 1 1 1 2 2 (pairStage 5) (pairHearer 5)
    (pairDecision 5) (pairSpeaker 5) (vectorOf 5) .nat 5 := by
  kernel_rfl
example : (pairProver 5).map (·.checked (jointAt 5)) = some true ∧
    (pairVerifier 5).map (·.checked (jointAt 5)) = some true := by
  decide +kernel
example : (pairProver 8).map (·.checked (jointAt 8)) = some true ∧
    (pairVerifier 8).map (·.checked (jointAt 8)) = some true := by
  decide +kernel

/-! ## A run with no probability -/

/-- The library of the line's unit and of the tree's unit with its reader, at the kind of
five. -/
def libraryFive : Library (jointAt 5) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, entryWithReader _ 1 1 1 2 2]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The library of the line's unit and of the tree's unit with its reader, at the kind of
eight. -/
def libraryEight : Library (jointAt 8) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, entryWithReader _ 1 1 1 2 2]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

variable {v : Vocabulary} (J : Interpretation v)

/-- The bytes of the proof that the prover at the stage of a length gives on two vectors, at an
offset of the line's hash; none where it gives no bytes. -/
def pairProof (length offset : Nat) (first second : List Nat) : Option (List UInt8) :=
  match pairProver length with
  | some prover =>
    match runFixed J offset (meaning J prover [] [.bytes ⟨#[]⟩, .tuple [],
        .tuple [.sequence (first.map Val.nat).toArray,
          .sequence (second.map Val.nat).toArray]]) with
    | .ok (.bytes proof) => some proof.data.toList
    | _ => none
  | none => none

/-- The verdict of the verifier at the stage of a length on a proof, at an offset. -/
def pairVerdict (length offset : Nat) (proof : List UInt8) : Option Bool :=
  verdictOn J (pairVerifier length) offset proof

end

@[expose] public section

/-- The first vector of five. -/
def firstFive : List Nat := [5, 9, 4, 7, 1]

/-- The second vector of five. -/
def secondFive : List Nat := [2, 3, 8, 6, 11]

/-- The proof at the vectors of five, at the offset 0: the roots 244 and 46, then at the first
handle the opening of the position 2 asked there, the leaf 4 and its siblings 8, 35 and 67
from the leaf up, and the opening of the position zero; at the second handle the opening of the
position 1 asked there and that of the position zero. The tree of five has eight leaves, the
last three the item at the last position. -/
def provedFive : List UInt8 :=
  [2, 244, 1, 1, 46, 5, 2, 4, 8, 35, 67, 5, 0, 5, 10, 30, 67, 6, 1, 3, 3, 41, 227, 1,
    6, 0, 2, 4, 41, 227, 1]

/-- The same proof with the first sibling of the first opening 9 in place of 8. -/
def wrongSiblingFive : List UInt8 :=
  [2, 244, 1, 1, 46, 5, 2, 4, 9, 35, 67, 5, 0, 5, 10, 30, 67, 6, 1, 3, 3, 41, 227, 1,
    6, 0, 2, 4, 41, 227, 1]

-- **The prover's proof at the length five, which is not a power of two, and the verifier in
-- hand accepts it.** The control: with one sibling changed the verifier rejects.
example : pairProof libraryFive.interpretation 5 0 firstFive secondFive = some provedFive := by
  decide +kernel
example : pairVerdict libraryFive.interpretation 5 0 provedFive = some true ∧
    pairVerdict libraryFive.interpretation 5 0 wrongSiblingFive = some false := by
  decide +kernel

/-- The first vector of eight. -/
def firstEight : List Nat := [5, 9, 4, 7, 1, 2, 3, 8]

/-- The second vector of eight. -/
def secondEight : List Nat := [2, 3, 8, 6, 11, 1, 0, 4]

/-- The proof at the vectors of eight, at the offset 2: the roots 4 and 232, then at the first
handle the opening of the position 5 asked there, the leaf 2 and its siblings 2, 28 and 142
from the leaf up, and the opening of the position zero; at the second handle the opening of the
position 2 asked there, the leaf 8, and that of the position zero. -/
def provedEight : List UInt8 :=
  [1, 4, 2, 232, 1, 6, 5, 2, 2, 28, 142, 1, 5, 0, 5, 10, 30, 83, 6, 2, 8, 7, 20, 157, 1,
    6, 0, 2, 4, 41, 157, 1]

/-- The same proof with the last sibling of the first opening 141 in place of 142. -/
def wrongSiblingEight : List UInt8 :=
  [1, 4, 2, 232, 1, 6, 5, 2, 2, 28, 141, 1, 5, 0, 5, 10, 30, 83, 6, 2, 8, 7, 20, 157, 1,
    6, 0, 2, 4, 41, 157, 1]

-- **The prover's proof at the length eight, and the verifier in hand accepts it**; with the
-- sibling next to the root changed the verifier rejects.
example : pairProof libraryEight.interpretation 8 2 firstEight secondEight =
    some provedEight := by
  decide +kernel
example : pairVerdict libraryEight.interpretation 8 2 provedEight = some true ∧
    pairVerdict libraryEight.interpretation 8 2 wrongSiblingEight = some false := by
  decide +kernel

end

end QuodLibraryTests.Tree.Programs
