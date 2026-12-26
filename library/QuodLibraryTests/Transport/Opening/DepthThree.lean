module

public import QuodLibraryTests.Transport.Opening.Run
public import QuodLibrary.Transport.Opening.InHand
public import DemonstrandumTests.Support.Unwritten

/-! A tree of depth three, in the two wrappers in hand.

The stage of `QuodLibraryTests.Support.VectorStage` at vectors of five naturals, whose tree has
three empty leaves, and at vectors of eight, whose tree has none.

**Run.** The honest bytes are the root, the item and its three siblings from the leaf up. At every
position of both lengths the verifier accepts them, and it asks the hash of one leaf and of three
nodes.

**Controls.** Of one opening whose siblings are three different digests, on a path with children on
both sides, the verifier refuses the siblings from the root down, each exchange of two neighbours,
another item, the opening of another position and an opening of two siblings. -/

namespace QuodLibraryTests.Transport.Opening.DepthThree

open Quod.Datum Demonstrandum
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (vectorOf vectorUse jointAt hearerAt decisionAt speakerAt
  transcriptAt vectorAt runNoted runFixed)
open QuodLibraryTests.FixedRun (namesOf)

@[expose] public section

/-! ## The stage at five and at eight -/

/-- The library of the line's unit, at the kind of five. -/
def five : Library (jointAt 5) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The library of the line's unit, at the kind of eight. -/
def eight : Library (jointAt 8) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The use of the kind of a length by the tree, at the layout of the length. -/
def uses (length : Nat) : List Use := (HashTree.shape? (vectorOf length)).toList.map fun layout =>
  ⟨vectorOf length, HashTree.code vectorUse 0 1 [] (vectorOf length) layout⟩

-- The depth and the number of empty leaves at five and at eight.
example : [5, 8].map (fun length => (HashTree.shape? (vectorOf length)).map fun layout =>
    (layout.depth.eval [] [], layout.pad.eval [] [])) = [some (3, 3), some (3, 0)] := by
  decide +kernel

/-- A wrapper at the code that reads the setups of the use at a length. -/
def filled (length : Nat) (wrapper : Resolved → Resolved) : Option Resolved :=
  (setupsDef? (jointAt length) 0 Core.unit (uses length) [none]).map fun code =>
    wrapper (.mk code 0 [] [] [] [])

/-- The verifier in hand at a length, around the hearer and the decision that asks once. -/
def verifier (length : Nat) : Option Resolved := filled length fun reader =>
  verifierInHand (jointAt length) (uses length) Run.root 0 1 1 (hearerAt length)
    (decisionAt length 1) reader 0 [Core.unit, transcriptAt length, Core.unit]

/-- The sender in hand at a length, around the speaking group and the decision that asks once. -/
def sender (length : Nat) : Option Resolved := filled length fun reader =>
  senderInHand (jointAt length) (uses length) [] Run.root 0 1 1 (speakerAt length)
    (decisionAt length 1) reader 0 []
    [Core.unit, vectorAt length, transcriptAt length, Core.unit, .tuple []]

example : [5, 8].map (fun length => ((verifier length).map (·.checked (jointAt length)),
    (sender length).map (·.checked (jointAt length)))) =
      List.replicate 2 (some true, some true) := by decide +kernel

/-! ## Run -/

variable {length : Nat} (library : Library (jointAt length))

/-- The bytes that the sender in hand gives on a vector, at an offset of the line's hash; none where
it gives no bytes. -/
def proof (offset : Nat) (vector : List Nat) : Option (List UInt8) := do
  match runFixed library.interpretation offset (meaning library.interpretation (← sender length) []
      [.bytes ⟨#[]⟩, .tuple [], .sequence (vector.map Val.nat).toArray]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of the verifier in hand on a proof, at an offset, with the hashes of the tree that
it asked: true where it accepts, false where it rejects, and none where it stops. -/
def verdict (offset : Nat) (proof : List UInt8) : Option (Bool × List String) := do
  let (outcome, asked) := (runNoted library.interpretation offset (meaning library.interpretation
    (← verifier length) [] [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨proof.toArray⟩])).run []
  match outcome with
  | .ok _ => some (true, namesOf asked)
  | .error .reject => some (false, namesOf asked)
  | _ => none

/-- An acceptance after the hashes of one path: a leaf and three nodes. -/
def accepted : Option (Bool × List String) := some (true, ["leaf", "node", "node", "node"])

-- At five consecutive offsets the five positions of a vector of five are opened, and at eight the
-- eight of a vector of eight.
example : (List.range 5).map (proof five · [5, 9, 4, 2, 7]) =
    [some [1, 20, 4, 9, 6, 25, 114], some [1, 20, 4, 4, 3, 35, 114],
      some [1, 20, 4, 2, 5, 35, 114], some [1, 20, 5, 7, 1, 11, 137, 1],
      some [1, 20, 4, 5, 10, 25, 114]] := by decide +kernel
example : (List.range 8).map (proof eight · [5, 9, 4, 2, 7, 20, 3, 6]) =
    [some [1, 95, 5, 2, 5, 35, 189, 1], some [1, 95, 5, 7, 21, 26, 137, 1],
      some [1, 95, 5, 20, 8, 26, 137, 1], some [1, 95, 5, 3, 7, 52, 137, 1],
      some [1, 95, 5, 6, 4, 52, 137, 1], some [1, 95, 5, 5, 10, 25, 189, 1],
      some [1, 95, 5, 9, 6, 25, 189, 1], some [1, 95, 5, 4, 3, 35, 189, 1]] := by decide +kernel
-- The verifier accepts each of them, after the hashes of one path.
example : (List.range 5).map (fun offset =>
    (proof five offset [5, 9, 4, 2, 7]).bind (verdict five offset)) =
      List.replicate 5 accepted := by decide +kernel
example : (List.range 8).map (fun offset =>
    (proof eight offset [5, 9, 4, 2, 7, 20, 3, 6]).bind (verdict eight offset)) =
      List.replicate 8 accepted := by decide +kernel

/-! ## Controls -/

-- At five, the opening of the position 1: accepted, and refused with its siblings from the root
-- down, with the first two or the last two exchanged, with another item, for the position 2, and
-- with two siblings.
example : [[1, 20, 4, 9, 6, 25, 114], [1, 20, 4, 9, 114, 25, 6], [1, 20, 4, 9, 25, 6, 114],
    [1, 20, 4, 9, 6, 114, 25], [1, 20, 4, 8, 6, 25, 114], [1, 20, 4, 4, 3, 35, 114],
    [1, 20, 3, 9, 6, 25]].map (fun proof => (verdict five 0 proof).map (·.1)) =
      some true :: List.replicate 6 (some false) := by decide +kernel
-- The same at eight.
example : [[1, 95, 5, 9, 6, 25, 189, 1], [1, 95, 5, 9, 189, 1, 25, 6],
    [1, 95, 5, 9, 25, 6, 189, 1], [1, 95, 5, 9, 6, 189, 1, 25], [1, 95, 5, 8, 6, 25, 189, 1],
    [1, 95, 5, 4, 3, 35, 189, 1], [1, 95, 3, 9, 6, 25]].map
      (fun proof => (verdict eight 6 proof).map (·.1)) =
        some true :: List.replicate 6 (some false) := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.DepthThree
