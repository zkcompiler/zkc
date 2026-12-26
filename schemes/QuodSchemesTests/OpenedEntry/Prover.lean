module

public import QuodSchemes.OpenedEntry.Generated
public import QuodLibraryTests.Support.FixedRun

/-! The generated prover and verifier of the opened entry deployed over the line with a tree as the
commitment of its kind, run.

In a run the fixed functions of the tests are in place of the line's hash and the tree's hashes
(`QuodLibraryTests.FixedRun.commitmentHashes`), at a slot and a digest of 32 bytes, with no
probability, and each hash of the tree is noted (`ran`). Each byte of a leaf's digest is one above
the one before it, so the bytes of a digest differ from place to place.

The prover in hand (`QuodSchemes.OpenedEntry.proverCode`), at a true claim and a vector, gives a
proof that the verifier in hand accepts: the frame of the root's digest, then the frame of the one
occurrence, which is the answer and the digests of its path with no position. The verifier refuses,
at the same functions, a proof that writes the position too, one with another sibling, one with
another answer, one with no occurrence, one with bytes left, and the proof of the true claim at the
false claim. -/

namespace QuodSchemesTests.OpenedEntry.Prover

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry
open QuodLibraryTests.FixedRun (run commitmentHashes namesOf)

@[expose] public section

/-- The interpretation of the scheme's library. -/
abbrev L : Interpretation vocabulary := library.interpretation

/-! ## A run with no probability -/

/-- What code in hand gives at arguments in a run at an offset of the line's hash: its outcome, and
the hashes of the tree that it asked, in order. -/
def ran (code : Resolved) (offset : Nat) (arguments : List (Val L.carrier)) :
    Except Ending (Val L.carrier) × List String :=
  let (outcome, asked) := (run (commitmentHashes L entries.key slot 3 digest offset 1)
    (meaning L code [] arguments)).run []
  (outcome, namesOf asked)

/-- The run of a prover at a Boolean claim and a vector, at an offset of the line's hash: its
outcome, and the hashes of the tree that it asked. -/
def runOn (prover : Resolved) (offset : Nat) (claim : Bool) (vector : List Nat) :
    Except Ending (Val L.carrier) × List String :=
  ran prover offset [.bytes ⟨#[]⟩, .bool claim, .sequence (vector.map Val.nat).toArray]

/-- The proof that a prover gives; none where it gives no bytes. -/
def proofOn (prover : Resolved) (offset : Nat) (claim : Bool) (vector : List Nat) :
    Option (List UInt8) :=
  match (runOn prover offset claim vector).1 with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The run of a verifier on a proof at a Boolean claim, at an offset. -/
def checkOn (verifier : Resolved) (offset : Nat) (claim : Bool) (proof : List UInt8) :
    Except Ending (Val L.carrier) × List String :=
  ran verifier offset [.bytes ⟨#[]⟩, .bool claim, .bytes ⟨proof.toArray⟩]

/-- The verdict of a verifier: true where it accepts, false where it rejects, and none where it
stops or asks what the fixed functions do not answer. -/
def verdictOn (verifier : Resolved) (offset : Nat) (claim : Bool) (proof : List UInt8) :
    Option Bool :=
  verdict (checkOn verifier offset claim proof).1

/-! ## The bytes of a proof -/

/-- The bytes of a digest whose first byte is given and whose every byte is a step above the one
before it, modulo 256. -/
def rising (first step : Nat) : List Nat :=
  (List.range digest).map fun place => (first + step * place) % 256

/-- What a proof writes for the bytes of a digest: each as a natural, so one of 128 or more in two
bytes. -/
def written (bytes : List Nat) : List UInt8 :=
  bytes.flatMap fun byte => if byte < 128 then [byte.toUInt8] else [byte.toUInt8, 1]

/-- A proof: the root's digest after its length, and after its length the occurrence, which is what
is written before the digests of the path, and these. -/
def framed (root : List Nat) (answered : List UInt8) (path : List (List Nat)) : List UInt8 :=
  let occurrence := answered ++ path.flatMap written
  (written root).length.toUInt8 :: written root ++ occurrence.length.toUInt8 :: occurrence

/-! ## The honest run -/

/-- The proof at the offset 0 and the vector of zeros: the root's digest, and the occurrence, the
answer 0 and the two digests of its path, of a leaf and of a node. -/
def zerosProof : List UInt8 := framed (rising 51 16) [0] [rising 1 1, rising 11 4]

-- The prover gives it, and the verifier accepts it. It is of 117 bytes: 48 of the root's digest, 32
-- and 34 of the digests of the path, the answer and the two lengths.
example : proofOn proverCode 0 true [0, 0, 0, 0] = some zerosProof ∧
    zerosProof.length = 117 := by decide +kernel
example : verdictOn verifierCode 0 true zerosProof = some true := by decide +kernel

-- The prover hashes four leaves, one empty leaf and three nodes, and the verifier one leaf and two
-- nodes.
example : (runOn proverCode 0 true [0, 0, 0, 0]).2 =
    ["leaf", "leaf", "leaf", "leaf", "leaf", "node", "node", "node"] := by decide +kernel
example : (checkOn verifierCode 0 true zerosProof).2 = ["leaf", "node", "node"] := by
  decide +kernel

/-! ## Refused -/

-- The position written before the answer; another sibling, which differs in its first byte alone or
-- in its last byte alone; another answer; no occurrence; a byte left after the occurrence; no
-- bytes.
example : [framed (rising 51 16) [1, 0] [rising 1 1, rising 11 4],
    framed (rising 51 16) [0] [rising 1 1, (rising 11 4).set 0 12],
    framed (rising 51 16) [0] [rising 1 1, (rising 11 4).set 31 136],
    framed (rising 51 16) [5] [rising 1 1, rising 11 4],
    48 :: written (rising 51 16), zerosProof ++ [0], []].map (verdictOn verifierCode 0 true) =
      List.replicate 7 (some false) := by decide +kernel

-- The proof above at the false claim, where the answer zero is accepted only as the natural drawn.
example : verdictOn verifierCode 0 false zerosProof = some false := by decide +kernel

end

end QuodSchemesTests.OpenedEntry.Prover
