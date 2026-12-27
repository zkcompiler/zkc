module

public import QuodLibraryTests.Transport.Opening.Stage
public import QuodLibrary.Transport.Opening.InHand

/-! The two wrappers in hand at the test library's stage, at its tree and at its payload in the
clear.

**Checked.** At both uses, the verifier in hand and the sender in hand are checked code in the
stage's vocabulary. Each has the wrapper's signature with the stage's types for its families,
and the interface that the wrapper's signature states: the line's hash, and at the tree its two
hashes too.

**Run.** Run by their meanings at the fixed functions of the tests, the sender in hand gives the
bytes that the wrappers give in `Run`, and the verifier in hand accepts them.

**Under the laws.** At the tree, with every premise of the laws given, the meaning of the
verifier in hand is the stage under the handler that checks, read by the line's reader from the
proof (`verifierInHand_process`), and the meaning of the sender in hand is the line's sender at
the speaking group under the handler that commits (`senderInHand_process`).

**Controls.** A wrapper in hand with its two packages in the other order, or with the package of
the commitments over no use, is refused by the check: its packages do not fill the wrapper's. -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt transcriptAt vectorAt
  vectorUse runFixed)
open QuodLibrary.HashTree (leafHash nodeHash)
open QuodLibraryTests.Transport.Opening

@[expose] public section

/-! ## The wrappers in hand at the stage -/

/-- The types of the verifier's claim, transcript and output at the stage. -/
def verifierTypes : List Ty := [Core.unit, transcriptAt 3, Core.unit]

/-- The types of the sender's claim, witness, transcript, output and results at the stage. -/
def senderTypes : List Ty := [Core.unit, vectorAt 3, transcriptAt 3, Core.unit, .tuple []]

/-- The verifier in hand at uses and a reader of their setups. -/
def verifierAt (uses : List Use) (reader : Resolved) : Resolved :=
  verifierInHand (jointAt 3) uses Run.root 0 1 1 (hearerAt 3) (decisionAt 3 2) reader 0
    verifierTypes

/-- The sender in hand at uses and a reader of their setups. -/
def senderAt (uses : List CommittingUse) (reader : Resolved) : Resolved :=
  senderInHand (jointAt 3) uses [] Run.root 0 1 1 (speakerAt 3) (decisionAt 3 2) reader 0 []
    senderTypes

/-- The bytes that a sender in hand gives on a vector, at an offset of the line's hash; none where
it gives no bytes. -/
def proofOf (sender : Resolved) (offset : Nat) (vector : List Nat) : Option (List UInt8) :=
  match runFixed J offset (meaning J sender [] [.bytes ⟨#[]⟩, .tuple [],
      .sequence (vector.map Val.nat).toArray]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of a verifier in hand on a proof, at an offset: true where it accepts, false where
it rejects, and none where it stops or asks what the fixed functions do not answer. -/
def verdictOf (verifier : Resolved) (offset : Nat) (proof : List UInt8) : Option Bool :=
  match runFixed J offset (meaning J verifier [] [.bytes ⟨#[]⟩, .tuple [],
      .bytes ⟨proof.toArray⟩]) with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

/-- Code in hand with other packages. -/
def withPackages : Resolved → List (ResolvedPackage × List Size) → Resolved
  | .mk code naturals families interfaces slots _, packages =>
    .mk code naturals families interfaces slots packages

/-! ## Checked, with the wrapper's interface -/

example : (verifierAt Run.uses Tree.reader).checked (jointAt 3) = true := by decide +kernel
example : (senderAt Run.committed Tree.reader).checked (jointAt 3) = true := by decide +kernel
example : (verifierAt Run.clear Clear.reader).checked (jointAt 3) = true := by decide +kernel
example : (senderAt Run.clearCommitted Clear.reader).checked (jointAt 3) = true := by decide +kernel

/-- The keys that the wrappers in hand at the tree ask: the line's hash and the tree's two. -/
def treeKeys : List OperationKey := [(QuodLibrary.Transport.hash 1 1).key,
  (leafHash vectorUse 1).key, (nodeHash vectorUse 1).key]

/-- The keys that the wrappers in hand at the payload in the clear ask: the line's hash. -/
def clearKeys : List OperationKey := [(QuodLibrary.Transport.hash 1 1).key]

-- Each signature is the wrapper's, with the stage's types for its families; each interface is
-- the wrapper's.
example : (verifierAt Run.uses Tree.reader).signature =
    ⟨0, [.bytes, Core.unit, .bytes], Core.unit, ⟨treeKeys, []⟩⟩ := by decide +kernel
example : (senderAt Run.committed Tree.reader).signature =
    ⟨0, [.bytes, Core.unit, vectorAt 3], .bytes, ⟨treeKeys, []⟩⟩ := by decide +kernel
example : (verifierAt Run.clear Clear.reader).signature =
    ⟨0, [.bytes, Core.unit, .bytes], Core.unit, ⟨clearKeys, []⟩⟩ := by decide +kernel
example : (senderAt Run.clearCommitted Clear.reader).signature =
    ⟨0, [.bytes, Core.unit, vectorAt 3], .bytes, ⟨clearKeys, []⟩⟩ := by decide +kernel
example : (verifierDef (jointAt 3) (Run.uses.map (·.kind)) (setupsType Run.uses)
      (checkingPackage (jointAt 3) Run.uses).signature Run.root 0 1 1).signature.interface =
    ⟨treeKeys, []⟩ := by decide +kernel
example : (senderDef (jointAt 3) (Run.uses.map (·.kind)) (setupsType Run.uses) []
      (committingPackage (jointAt 3) Run.committed).signature Run.root 0 1 1).signature.interface =
    ⟨treeKeys, []⟩ := by decide +kernel
example : (verifierDef (jointAt 3) (Run.clear.map (·.kind)) (setupsType Run.clear)
      (checkingPackage (jointAt 3) Run.clear).signature Run.root 0 1 1).signature.interface =
    ⟨clearKeys, []⟩ := by decide +kernel
example : (senderDef (jointAt 3) (Run.clear.map (·.kind)) (setupsType Run.clear) []
      (committingPackage (jointAt 3) Run.clearCommitted).signature
      Run.root 0 1 1).signature.interface = ⟨clearKeys, []⟩ := by decide +kernel

/-! ## Run: the bytes of `Run`, accepted -/

example : proofOf (senderAt Run.committed Tree.reader) 2 [5, 9, 4] =
    some [1, 135, 3, 9, 6, 23, 3, 9, 6, 23] := by decide +kernel
example : verdictOf (verifierAt Run.uses Tree.reader) 2 [1, 135, 3, 9, 6, 23, 3, 9, 6, 23] =
    some true := by decide +kernel
example : verdictOf (verifierAt Run.uses Tree.reader) 2 [1, 135, 3, 9, 6, 23, 3, 9, 5, 23] =
    some false := by decide +kernel
example : proofOf (senderAt Run.clearCommitted Clear.reader) 2 [5, 9, 4] =
    some [3, 5, 9, 4, 1, 5, 1, 5] := by decide +kernel
example : verdictOf (verifierAt Run.clear Clear.reader) 2 [3, 5, 9, 4, 1, 5, 1, 5] =
    some true := by decide +kernel

/-! ## Under the laws, at the tree -/

namespace Tree

/-- The types of the verifier, read at no naturals, begin with the claim's. -/
theorem typedInHand : (verifierTypes.map (Ty.family [] [] [])).head? = some fun _ => claim :=
  rfl

/-- The types of the sender, read at no naturals, begin with the claim's and the witness's. -/
theorem typedSenderInHand :
    (senderTypes.map (Ty.family [] [] [])).take 2 = [fun _ => claim, fun _ => witness] :=
  rfl

/-- **The verifier in hand at the tree** is the stage under the handler that checks, read by the
line's reader from the proof. -/
theorem verifier_process :
    meaning J (verifierAt Run.uses reader) [] (encodeAll J.carrier _ (toVerify proofBytes)) =
      verifierProcess J 0 (lineDraw J 1 1)
        (lineCell J install.admitted Run.root.data.toList
          (lineInput J 0 [] claim (toVerify proofBytes).1 (toVerify proofBytes).2.1))
        (groundsOf Run.uses) test (meaning J (hearerAt 3) [] [encode J.carrier claim ()])
        (fun view => meaning J (decisionAt 3 2) [] [encode J.carrier claim (), view])
        proofBytes :=
  verifierInHand_process J install (jointAt 3) holds Run.uses test serves setups shares
    Run.root 0 (hearerAt 3) (decisionAt 3 2) [] verifierTypes claim typedInHand hears
    decision_only (toVerify proofBytes) reader (carried ())

/-- **The sender in hand at the tree** is the line's sender at the speaking group under the
handler that commits. -/
theorem sender_process :
    meaning J (senderAt Run.committed reader) [] (encodeAll J.carrier _ toProve) =
      senderProcess J 0 install.admitted Run.root.data.toList
        (lineInput J 0 [] claim toProve.1 toProve.2.1)
        ((·.1) <$> (simulateQ (committing J (groundsOf Run.uses) programs)
          (meaning J (speakerAt 3) [] [encode J.carrier claim (), encode J.carrier witness known]
            >>= fun result => meaning J (decisionAt 3 2) []
              [encode J.carrier claim (), givenView J result])).run []) :=
  senderInHand_process J install (jointAt 3) holds Run.uses Run.runs programs serves setups
    commitShares Run.root 0 (speakerAt 3) (decisionAt 3 2) [] [] senderTypes claim witness
    typedSenderInHand rfl [] local_ speaks triple decision_only toProve reader (carried ())

end Tree

/-! ## Controls: the packages in the other order, a use missing -/

example : (withPackages (verifierAt Run.uses Tree.reader)
    [(checkingInHand (jointAt 3) Run.uses, []),
      (.mk (linePackage 1 1) 0 [] [] [] [], [])]).checked (jointAt 3) = false := by
  decide +kernel
example : (withPackages (senderAt Run.committed Tree.reader)
    [(committingInHand (jointAt 3) Run.committed, []),
      (.mk (senderPackage 1 1) 0 [] [] [] [], [])]).checked (jointAt 3) = false := by
  decide +kernel
example : (withPackages (verifierAt Run.uses Tree.reader)
    [(.mk (linePackage 1 1) 0 [] [] [] [], []),
      (checkingInHand (jointAt 3) [], [])]).checked (jointAt 3) = false := by
  decide +kernel
example : (withPackages (senderAt Run.committed Tree.reader)
    [(.mk (senderPackage 1 1) 0 [] [] [] [], []),
      (committingInHand (jointAt 3) [], [])]).checked (jointAt 3) = false := by
  decide +kernel

end

end QuodLibraryTests.Commitment.Premises
