module

public import QuodSchemes.OpenedEntry.Prover
public import QuodLibraryTests.Tree.Prover

/-! The scheme's prover and verifier in hand, run.

The prover in hand of the opened entry (`QuodSchemes.OpenedEntry.Generated.proverCode`), at a true
claim and the vector of zeros, gives a proof that the verifier in hand accepts, at the fixed
functions of `QuodLibraryTests.Tree.Prover` (`runCached`) at three slots a line and the offset
zero of the line's hash: the frame of the root's digest, then the frame of the one opening, the
position, the leaf and the digests of its path. A control where a hypothesis of the goal of
completeness fails and the verifier refuses is `QuodSchemesTests.OpenedEntry.Swapped`. -/

namespace QuodSchemesTests.OpenedEntry.Prover

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodLibraryTests.Tree.Prover (runCached)

@[expose] public section

/-! ## The honest run -/

/-- The proof that a prover gives at a Boolean claim and a vector, at an offset of the line's
hash, three slots a line; none where it gives no bytes. -/
def proofOn (prover : Resolved) (offset : Nat) (claim : Bool) (vector : List Nat) :
    Option (List UInt8) :=
  match (runCached QuodSchemes.OpenedEntry.library.interpretation offset
      (meaning QuodSchemes.OpenedEntry.library.interpretation prover []
        [.bytes ⟨#[]⟩, .bool claim, .sequence (vector.map Val.nat).toArray]) ([], []) 3).1 with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of a verifier on a proof at a Boolean claim, at an offset: true where it accepts,
false where it rejects, and none where it stops or asks what the fixed functions do not
answer. -/
def verdictOn (verifier : Resolved) (offset : Nat) (claim : Bool) (proof : List UInt8) :
    Option Bool :=
  match (runCached QuodSchemes.OpenedEntry.library.interpretation offset
      (meaning QuodSchemes.OpenedEntry.library.interpretation verifier []
        [.bytes ⟨#[]⟩, .bool claim, .bytes ⟨proof.toArray⟩]) ([], []) 3).1 with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

/-- The run of a prover at a true claim and a vector, at an offset: its proof, and the verdict of
the scheme's verifier in hand on it. -/
def honestRun (prover : Resolved) (offset : Nat) (vector : List Nat) :
    Option (List UInt8) × Option Bool :=
  match proofOn prover offset true vector with
  | some proof => (some proof, verdictOn verifierCode offset true proof)
  | none => (none, none)

-- At the offset zero, the proof: the frame of the root's digest 51, then the frame of the
-- opening at the position 3, the leaf 0 and the digests 1 and 11 of its path; accepted.
example : honestRun proverCode 0 [0, 0, 0, 0] = (some [1, 51, 4, 3, 0, 1, 11], some true) := by
  decide +kernel

end

end QuodSchemesTests.OpenedEntry.Prover
