module

public import QuodLibraryTests.Transport.Opening.InHand

/-! The two wrappers in hand at two commitments of one label, run.

The kind is that of `QuodLibraryTests.Support.VectorStage`. The hearer hears a handle and draws a
position, twice; the decision asks the first handle at the first position and the second handle at
the second; the speaking group commits to the two vectors of its witness, in order. The runs are
at the fixed functions of the tests and at the offset 2 of the line's hash.

**Two roots.** At the vectors 5, 9, 4 and 5, 9, 8 both positions are 2. The prover opens each
handle from the vector committed at it, and the verifier checks each occurrence against the root
heard at the handle asked: it refuses the two occurrences in the other order, and the first one at
both handles.

**One root of two vectors.** Under the fixed functions the vectors 5, 9, 4 and 4, 12, 4 have one
root, and the positions are 2 and 1. The prover opens the second handle to 12, the item of the
vector committed there, where the first vector has 9: it finds what it keeps by the name of the
handle, and not by the root. The verifier has the root alone, and takes the item 9 there too.

**One vector committed twice.** Each handle is opened at the position asked at it, and the two
occurrences in the other order are refused.

**The payload in the clear.** The two vectors of one root are sent whole, and each answer is that
of the vector at its handle. -/

namespace QuodLibraryTests.Transport.Opening.TwoCommitments

open Quod.Datum Demonstrandum QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt vectorHandle vectorAt runFixed)
open QuodLibraryTests.Commitment.Premises (J verdictOf)

/-! ## The stage -/

/-- A position in a vector of three. -/
def position : Ty := .bounded (.literal 3)

/-- The transcript: a handle and the position drawn after it, twice. -/
def transcriptTwo : Ty := .tuple [vectorHandle, position, vectorHandle, position]

/-- The witness: two vectors. -/
def vectors : Ty := .tuple [vectorAt 3, vectorAt 3]

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def spokenTwo : Ty := .tuple [transcriptTwo, Core.unit, .tuple []]

/-- Code in hand with nothing to fill, in the vocabulary of the stage. -/
def programOf (signature : Signature) (body : List Statement) : Resolved :=
  .mk { vocabulary := jointAt 3, families := [], interfaces := [], slots := [], packages := [],
        signature, body := .mk body 0 } 0 [] [] [] []

/-- The hearer: it hears a handle and draws a position, twice. -/
def hearerTwo : Resolved :=
  programOf ⟨0, [Core.unit], transcriptTwo,
    ⟨[Core.coin.key, .ofKind (key% "vector") .receive], []⟩⟩ [
    .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .compute transcriptTwo (.tuple [3, 2, 1, 0])]

/-- The decision: it asks each handle at the position drawn after it. -/
def decisionTwo : Resolved :=
  programOf ⟨0, [Core.unit, transcriptTwo], Core.unit,
    ⟨[.ofKind (key% "vector") .query], []⟩⟩ [
    .compute vectorHandle (.project 0 0),
    .compute position (.project 1 1),
    .compute vectorHandle (.project 2 2),
    .compute position (.project 3 3),
    .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [3, 2],
    .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [2, 1],
    .compute Core.unit (.tuple [])]

/-- The speaking group: it commits to a vector and hears a position, twice. -/
def speakerTwo : Resolved :=
  programOf ⟨0, [Core.unit, vectors], spokenTwo,
    ⟨[.ofKind (key% "vector") .send, Core.getCoin.key], []⟩⟩ [
    .compute (vectorAt 3) (.project 0 0),
    .compute (vectorAt 3) (.project 1 1),
    .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [1],
    .op position Core.getCoin.key ⟨[], [position]⟩ [],
    .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [2],
    .op position Core.getCoin.key ⟨[], [position]⟩ [],
    .compute transcriptTwo (.tuple [3, 2, 1, 0]),
    .compute Core.unit (.tuple []),
    .compute (.tuple []) (.tuple []),
    .compute spokenTwo (.tuple [2, 1, 0])]

/-! ## The wrappers in hand -/

/-- The verifier in hand at uses and a reader of their setups. -/
def verifierTwo (uses : List Use) (reader : Resolved) : Resolved :=
  verifierInHand (jointAt 3) uses Run.root 0 1 1 hearerTwo decisionTwo reader 0
    [Core.unit, transcriptTwo, Core.unit]

/-- The sender in hand at uses and a reader of their setups. -/
def senderTwo (uses : List Use) (reader : Resolved) : Resolved :=
  senderInHand (jointAt 3) uses [] Run.root 0 1 1 speakerTwo decisionTwo reader 0 []
    [Core.unit, vectors, transcriptTwo, Core.unit, .tuple []]

example : [(verifierTwo Run.uses Commitment.Premises.Tree.reader).checked (jointAt 3),
    (senderTwo Run.uses Commitment.Premises.Tree.reader).checked (jointAt 3),
    (verifierTwo Run.clear Commitment.Premises.Clear.reader).checked (jointAt 3),
    (senderTwo Run.clear Commitment.Premises.Clear.reader).checked (jointAt 3)] =
      List.replicate 4 true := by decide +kernel

/-- The bytes that a sender in hand gives on two vectors, at the offset 2; none where it gives no
bytes. -/
def proofOfTwo (sender : Resolved) (first second : List Nat) : Option (List UInt8) :=
  let vector (items : List Nat) : Val J.carrier := .sequence (items.map Val.nat).toArray
  match runFixed J 2 (meaning J sender [] [.bytes ⟨#[]⟩, .tuple [],
      .tuple [vector first, vector second]]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The proof of the sender in hand at the tree. -/
def treeProof : List Nat → List Nat → Option (List UInt8) :=
  proofOfTwo (senderTwo Run.uses Commitment.Premises.Tree.reader)

/-- The verdicts of the verifier in hand at the tree, at the offset 2. -/
def treeVerdicts : List (List UInt8) → List (Option Bool) :=
  List.map (verdictOf (verifierTwo Run.uses Commitment.Premises.Tree.reader) 2)

/-! ## Two roots -/

example : treeProof [5, 9, 4] [5, 9, 8] =
    some [2, 135, 1, 2, 147, 1, 3, 4, 1, 35, 3, 8, 1, 35] := by decide +kernel
-- The occurrences in the other order, and the first at both handles, are refused.
example : treeVerdicts [[2, 135, 1, 2, 147, 1, 3, 4, 1, 35, 3, 8, 1, 35],
    [2, 135, 1, 2, 147, 1, 3, 8, 1, 35, 3, 4, 1, 35],
    [2, 135, 1, 2, 147, 1, 3, 4, 1, 35, 3, 4, 1, 35]] = [some true, some false, some false] := by
  decide +kernel

/-! ## One root of two vectors -/

example : treeProof [5, 9, 4] [4, 12, 4] =
    some [2, 135, 1, 2, 135, 1, 3, 4, 1, 35, 3, 12, 5, 23] := by decide +kernel
-- Accepted, as is the first vector's item at the second handle.
example : treeVerdicts [[2, 135, 1, 2, 135, 1, 3, 4, 1, 35, 3, 12, 5, 23],
    [2, 135, 1, 2, 135, 1, 3, 4, 1, 35, 3, 9, 6, 23]] = [some true, some true] := by
  decide +kernel

/-! ## One vector committed twice -/

example : treeProof [5, 9, 4] [5, 9, 4] =
    some [2, 135, 1, 2, 135, 1, 3, 4, 1, 35, 3, 9, 6, 23] := by decide +kernel
example : treeVerdicts [[2, 135, 1, 2, 135, 1, 3, 9, 6, 23, 3, 4, 1, 35]] = [some false] := by
  decide +kernel

/-! ## The payload in the clear -/

example : proofOfTwo (senderTwo Run.clear Commitment.Premises.Clear.reader) [5, 9, 4] [4, 12, 4] =
    some [3, 5, 9, 4, 3, 4, 12, 4, 1, 5, 1, 4] := by decide +kernel
example : [[3, 5, 9, 4, 3, 4, 12, 4, 1, 5, 1, 4], [3, 5, 9, 4, 3, 4, 12, 4, 1, 4, 1, 5]].map
    (verdictOf (verifierTwo Run.clear Commitment.Premises.Clear.reader) 2) =
      [some true, some false] := by decide +kernel

end QuodLibraryTests.Transport.Opening.TwoCommitments
