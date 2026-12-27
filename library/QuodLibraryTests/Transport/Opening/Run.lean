module

public import QuodLibrary.Transport.Opening.Datum
public import QuodLibrary.HashTree.Prover.Datum
public import QuodLibrary.Clear.Prover.Datum
public import Demonstrandum.Semantics.Spec.Eval
public import QuodLibraryTests.Support.VectorStage

/-! The two wrappers with the packages that keep the commitments, run.

The stage is that of `QuodLibraryTests.Support.VectorStage`: a vector of three, one coin, and a
decision that asks the position drawn twice. The two packages hold a value for each handle beside
their state, and the wrappers are run by the language's own `eval`, against the fixed functions
of the tests.

**The tree.** At the offset 0 the position is 2. The proof is the frame of the root, whose one byte
is 135, then for each query, the second at the same position too, the frame of the answer 4 and of
its siblings, the leaf's first: `1`, the hash of the empty leaf, and `35`. No position is written,
and each digest is written in its one byte. The verifier accepts it. The controls are rejected: the
opening of another position; the second occurrence wrong and the first right; an answer that is not
the vector's; an occurrence missing; a byte and a chunk left over.

**The payload in the clear.** The payload is sent once, and at each query the answer alone. The
coin is drawn from what was said, so at the offset 2 it is the position 0 here, and with the tree it
is 1. The controls are rejected: a second answer that is not the payload's; an occurrence missing;
one too many. -/

namespace QuodLibraryTests.Transport.Opening.Run

open Quod.Datum QuodLibrary QuodLibrary.Transport QuodLibrary.Commitment Demonstrandum OracleSpec
  OracleComp
open QuodLibraryTests.VectorStage (vectorOf jointAt hearerAt decisionAt speakerAt library runFixed)

@[expose] public section

/-! ## The wrappers at the stage -/

/-- The kind of the stage: vectors of three. -/
def kind : KindDecl := vectorOf 3

/-- The use of the kind by the tree, at the layout of its length. -/
def uses : List Use := (HashTree.shape? kind).toList.map fun layout =>
  ⟨kind, HashTree.code kind.key 0 1 [] kind layout⟩

/-- The layout of that length. -/
def layout : HashTree.Layout := (HashTree.shape? kind).get (by decide +kernel)

/-- What a prover runs of the tree. -/
def runs (_ : Use) : CommittingCode := HashTree.committing kind.key 0 1 [] kind layout

/-- The use of the kind by the tree, with what a prover runs of it. -/
abbrev committed : List CommittingUse := committingUses runs uses

/-- The interpretation of the run. -/
abbrev J := library.interpretation

/-- The root that the line starts with. -/
def root : ByteArray := ⟨#[7]⟩

/-- The meaning of the code that reads the naturals of the input. -/
def naturalsMeaning : Meaning J :=
  meaning J (.mk (QuodLibrary.Transport.naturalsCode 0 1 1 0) 0 [] [] [] [])

/-- What fills the slot of the setups, at a claim's type and the paths in it; a fault where they
do not fit. -/
def setupsMeaning (claim : Ty) (uses : List Use) (paths : List (Option (List Nat))) : Meaning J :=
  match setupsDef? (jointAt 3) 0 claim uses paths with
  | some code => meaning J (.mk code 0 [] [] [] [])
  | none => fun _ _ => exit .fault

/-- What a claim of the stage is, the value of one, and the paths in it to the setups of the uses.
The claim of the tests is the unit, and then every use takes the unit. -/
structure Stated where
  /-- The type of the claim. -/
  claim : Ty := Core.unit
  /-- The value of the claim. -/
  value : Val J.carrier := .tuple []
  /-- For each use, the path in the claim to its setup, or none. -/
  paths : List Use → List (Option (List Nat)) := List.map fun _ => none

/-- The meaning that fills the slot of the setups at a claim. -/
def Stated.setups (stated : Stated) (uses : List Use) : Meaning J :=
  setupsMeaning stated.claim uses (stated.paths uses)

/-- The family of the claim: its type, at every naturals. -/
def Stated.family (stated : Stated) (_ : List Nat) : GroundTy := stated.claim.eval [] [] []

/-- The verifier's wrapper with the package that checks the uses, run by `eval`. -/
def verifier (uses : List Use := uses) (stated : Stated := {}) : Meaning J :=
  let keeper := checkingPackage (jointAt 3) uses
  eval J
    ⟨[stated.family, fun _ => .tuple [], fun _ => .tuple []],
      [meaning J (hearerAt 3), meaning J (decisionAt 3 2), naturalsMeaning, stated.setups uses],
      [packageMeaning J (.mk (QuodLibrary.Transport.linePackage 1 1) 0 [] [] [] []),
        evalPackage J ⟨[], uses.map fun use => meaning J use.code.check, []⟩ keeper]⟩
    (verifierDef (jointAt 3) [kind] (setupsType uses) keeper.signature root 0 1 1)

/-- The prover's wrapper with the package that commits to the uses, run by `eval`. -/
def prover (uses : List CommittingUse := committed) (stated : Stated := {}) : Meaning J :=
  let keeper := committingPackage (jointAt 3) uses
  eval J
    ⟨[stated.family, fun _ => .tuple [], fun _ => .tuple [], fun _ => .tuple [],
        fun _ => .tuple []],
      [meaning J (speakerAt 3), meaning J (decisionAt 3 2), naturalsMeaning,
        stated.setups (checkedUses uses)],
      [packageMeaning J (.mk (QuodLibrary.Transport.senderPackage 1 1) 0 [] [] [] []),
        evalPackage J ⟨[], uses.flatMap fun use =>
          [meaning J use.committing.commit, meaning J use.committing.present], []⟩ keeper]⟩
    (senderDef (jointAt 3) [kind] (setupsType (checkedUses uses)) [] keeper.signature root 0 1 1)

/-- The bytes of the proof that the prover gives on a vector, at an offset of the line's hash;
none where it gives no bytes. -/
def proof (offset : Nat) (vector : List Nat) (uses : List CommittingUse := committed)
    (stated : Stated := {}) : Option (List UInt8) :=
  match runFixed J offset (prover uses stated [] [.bytes ⟨#[]⟩, stated.value,
      .sequence (vector.map Val.nat).toArray]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of the verifier on a proof, at an offset: true where it accepts, false where it
rejects, and none where it stops or asks what the fixed functions do not answer. -/
def verdict (offset : Nat) (proof : List UInt8) (uses : List Use := uses)
    (stated : Stated := {}) : Option Bool :=
  match runFixed J offset
      (verifier uses stated [] [.bytes ⟨#[]⟩, stated.value, .bytes ⟨proof.toArray⟩]) with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

/-- The payload as its own commitment, for the same kind. -/
def clear : List Use := [⟨kind, Clear.code [] [] kind⟩]

/-- What a prover runs of it. -/
def clearRuns (_ : Use) : CommittingCode := Clear.committing [] [] kind

/-- The use of the kind by the payload in the clear, with what a prover runs of it. -/
abbrev clearCommitted : List CommittingUse := committingUses clearRuns clear

/-! ## The tree: bytes, verdicts, controls -/

example : [0, 1, 2].map (proof · [5, 9, 4]) =
    [some [1, 135, 3, 4, 1, 35, 3, 4, 1, 35], some [1, 135, 3, 5, 10, 23, 3, 5, 10, 23],
      some [1, 135, 3, 9, 6, 23, 3, 9, 6, 23]] := by decide +kernel
example : verdict 0 [1, 135, 3, 4, 1, 35, 3, 4, 1, 35] = some true := by decide +kernel
-- Rejected: the opening of another position; the second occurrence wrong and the first right; an
-- answer that is not the vector's; an occurrence missing; a byte and a chunk left over.
example : [[1, 135, 3, 5, 10, 23, 3, 5, 10, 23], [1, 135, 3, 4, 1, 35, 3, 4, 2, 35],
    [1, 135, 3, 9, 1, 35, 3, 9, 1, 35], [1, 135, 3, 4, 1, 35],
    [1, 135, 3, 4, 1, 35, 3, 4, 1, 35, 0],
    [1, 135, 3, 4, 1, 35, 3, 4, 1, 35, 3, 4, 1, 35]].map
      (verdict 0 ·) = List.replicate 6 (some false) := by decide +kernel

/-! ## The payload in the clear: bytes, verdicts, controls -/

example : proof 2 [5, 9, 4] clearCommitted = some [3, 5, 9, 4, 1, 5, 1, 5] := by decide +kernel
-- Rejected: a second answer that is not the payload's; an occurrence missing; one too many.
example : [[3, 5, 9, 4, 1, 5, 1, 5], [3, 5, 9, 4, 1, 5, 1, 4], [3, 5, 9, 4, 1, 5],
    [3, 5, 9, 4, 1, 5, 1, 5, 1, 5]].map (verdict 2 · clear) =
      [some true, some false, some false, some false] := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Run
