module

public import QuodSchemes.OpenedEntry.Committed.Generated
public import QuodLibraryTests.Support.VectorStage

/-! The generated prover and verifier of the opened entry deployed over the line with a tree as the
commitment of its kind, run.

The prover in hand (`QuodSchemes.OpenedEntry.Committed.Generated.proverCode`), at a true claim and
a vector, gives a proof that the verifier in hand accepts, at the fixed functions of
`QuodLibraryTests.VectorStage` (`runCached`) at three slots a line: the frame of the root's digest,
then the frame of the one occurrence, which is the answer and the digests of its path with no
position. The verifier refuses, at the same functions, a proof that writes the position too, one
with another sibling, one with another answer, one with no occurrence, one with bytes left, and the
proof of the true claim at the false claim. -/

namespace QuodSchemesTests.OpenedEntry.Committed.Prover

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry.Committed
open QuodSchemes.OpenedEntry.Committed.Generated
open QuodLibraryTests.VectorStage (runCached Caches)

@[expose] public section

/-- The interpretation of the scheme's library. -/
abbrev L : Interpretation vocabulary := library.interpretation

/-- The run of a prover at a Boolean claim and a vector, at an offset of the line's hash, three
slots a line: its outcome, the cells of the line and the hashes of the tree that it asked. -/
def runOn (prover : Resolved) (offset : Nat) (claim : Bool) (vector : List Nat) :
    Except Ending (Val L.carrier) × Caches :=
  runCached L offset (meaning L prover []
    [.bytes ⟨#[]⟩, .bool claim, .sequence (vector.map Val.nat).toArray]) ([], []) 3

/-- The proof that a prover gives; none where it gives no bytes. -/
def proofOn (prover : Resolved) (offset : Nat) (claim : Bool) (vector : List Nat) :
    Option (List UInt8) :=
  match (runOn prover offset claim vector).1 with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The run of a verifier on a proof at a Boolean claim, at an offset. -/
def checkOn (verifier : Resolved) (offset : Nat) (claim : Bool) (proof : List UInt8) :
    Except Ending (Val L.carrier) × Caches :=
  runCached L offset (meaning L verifier []
    [.bytes ⟨#[]⟩, .bool claim, .bytes ⟨proof.toArray⟩]) ([], []) 3

/-- The verdict of a verifier: true where it accepts, false where it rejects, and none where it
stops or asks what the fixed functions do not answer. -/
def verdictOn (verifier : Resolved) (offset : Nat) (claim : Bool) (proof : List UInt8) :
    Option Bool :=
  match (checkOn verifier offset claim proof).1 with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

/-! ## The honest run -/

-- At the offset 0 and the vector of zeros, the proof: the frame of the root's digest 51, then the
-- frame of the occurrence, the answer 0 and the digests 1 and 11 of its path; accepted.
example : proofOn proverCode 0 true [0, 0, 0, 0] = some [1, 51, 3, 0, 1, 11] := by decide +kernel
example : verdictOn verifierCode 0 true [1, 51, 3, 0, 1, 11] = some true := by decide +kernel

-- The prover hashes four leaves, one empty leaf and three nodes, and the verifier one leaf and two
-- nodes.
example : (runOn proverCode 0 true [0, 0, 0, 0]).2.2 =
    ["leaf", "leaf", "leaf", "leaf", "leaf", "node", "node", "node"] := by decide +kernel
example : (checkOn verifierCode 0 true [1, 51, 3, 0, 1, 11]).2.2 =
    ["leaf", "node", "node"] := by decide +kernel

/-! ## Refused -/

-- The position written before the answer; another sibling; another answer; no occurrence; a byte
-- left after the occurrence; no bytes.
example : [[1, 51, 4, 1, 0, 1, 11], [1, 51, 3, 0, 1, 12], [1, 51, 3, 5, 1, 11], [1, 51],
    [1, 51, 3, 0, 1, 11, 0], []].map (verdictOn verifierCode 0 true) =
      List.replicate 6 (some false) := by decide +kernel

-- The proof above at the false claim, where the answer zero is accepted only as the natural drawn.
example : verdictOn verifierCode 0 false [1, 51, 3, 0, 1, 11] = some false := by decide +kernel

end

end QuodSchemesTests.OpenedEntry.Committed.Prover
