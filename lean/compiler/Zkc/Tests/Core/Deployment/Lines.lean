import Zkc.Tests.Core.Deployment.LineHelpers

/-!
The lines of a scheme against the deployment's layers: on every fixture that has lines, the
prover under its lines gives the proof that the deployed prover gives, byte for byte, and the
two verifiers give one verdict on that proof and on each of eight changed proofs and statements.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- The derived Schnorr scheme: the transcript's start on a plain session. -/
theorem lines_schnorr_plain :
    toyRow admittedSuite schnorrDecl schnorrDeployed = true := by
  decide +kernel

/-- The derived Schnorr scheme with a session tag. -/
theorem lines_schnorr_tagged :
    toyRow admittedSuite schnorrTaggedDecl schnorrTaggedDeployed = true := by
  decide +kernel

/-- The derived Schnorr scheme with a session tag and application bytes. -/
theorem lines_schnorr_tagged_other_app :
    toyRow admittedSuite schnorrTaggedOtherAppDecl schnorrTaggedOtherAppDeployed = true := by
  decide +kernel

/-- The derived Schnorr scheme with application context bytes. -/
theorem lines_schnorr_app_ctx :
    toyRow admittedSuite schnorrAppCtxDecl schnorrAppCtxDeployed = true := by
  decide +kernel

/-- The row is a comparison that can fail: the lines of one declaration against the deployment
of another, whose session differs, are no row. -/
theorem lines_row_fails :
    toyRow admittedSuite schnorrDecl schnorrTaggedDeployed = false ∧
    toyRow admittedSuite schnorrTaggedDecl schnorrDeployed = false := by
  decide +kernel

/-- Several public coins in sequence. -/
theorem lines_shapes_multiDraw :
    toyRow admittedSuite multiDrawDecl multiDrawDeployed = true := by
  decide +kernel

/-- A subprotocol applied twice. -/
theorem lines_shapes_doubleApply :
    toyRow admittedSuite doubleApplyDecl doubleApplyDeployed = true := by
  decide +kernel

/-- A loop of rounds. -/
theorem lines_shapes_loopSchnorr :
    toyRow admittedSuite loopSchnorrDecl loopSchnorrDeployed = true := by
  decide +kernel

/-- A choice branch in streaming layout. -/
theorem lines_shapes_branchingStreaming :
    toyRow admittedSuite branchingStreamingDecl branchingStreamingDeployed = true := by
  decide +kernel

/-- A chain of applications eight deep (diamond DAG): the prover under its lines gives `[9, 2]`
and its verifier accepts it. -/
theorem lines_shapes_dagSchnorr_proves_lined :
    rowProvesLined deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      (fixedNonceSource 5) (fixedNonceSource 0) 7 13 [9, 2] = true := by
  decide +kernel

/-- Diamond DAG: the deployed prover gives `[9, 2]` and the deployed verifier accepts it. -/
theorem lines_shapes_dagSchnorr_proves_layered :
    rowProvesLayered deployModel 512 schnorrInputs dagSchnorrDeployed
      (fixedNonceSource 5) (fixedNonceSource 0) 7 13 [9, 2] = true := by
  decide +kernel

/-- Diamond DAG changed-proof refusals (changes 0 through 7, one pair of verifiers each). -/
theorem lines_shapes_dagSchnorr_changed_0 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 0 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_1 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 1 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_2 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 2 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_3 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 3 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_4 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 4 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_5 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 5 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_6 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 6 1 = true := by
  decide +kernel

theorem lines_shapes_dagSchnorr_changed_7 :
    rowChangedAllRefused deployModel 512 schnorrInputs deployEncoder admittedDag dagSchnorrDecl
      dagSchnorrDeployed (fixedNonceSource 0) 13 [9, 2] 7 1 = true := by
  decide +kernel

/-- An authored scheme: the transport alone. -/
theorem lines_authored : toyRow admittedSuite authoredDecl authoredDeployed = true := by
  decide +kernel

theorem lines_carried_row :
    toyRow admittedSuite schnorrCarriedDecl schnorrCarriedDeployed = true := by
  decide +kernel

theorem lines_carried_row_alt :
    toyRowAt admittedSuite schnorrCarriedDecl schnorrCarriedDeployed 2 4 = true := by
  decide +kernel

theorem lines_carried_proof_bytes :
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.resolve deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
          (by decide +kernel)) 7 13).map List.length = some 3 ∧
    linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.resolve deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
          (by decide +kernel)) 2 4 = some [9, 10, 3] := by
  decide +kernel

/-- A layout that recovers a message: the proof is the carried challenge and the response, the
verifier reads it whole and recovers the commitment from the statement and the two. -/
theorem lines_compact_row :
    toyRow admittedSuite schnorrCompactDecl schnorrCompactDeployed = true := by
  decide +kernel

/-- Compact layout at the witness `2` where the challenge is `10`. -/
theorem lines_compact_row_alt :
    toyRowAt admittedSuite schnorrCompactDecl schnorrCompactDeployed 2 4 = true := by
  decide +kernel

theorem lines_compact_proof_length :
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.resolve deployEncoder admittedSuite schnorrCompactDecl).toOption.join.get
          (by decide +kernel)) 7 13).map List.length = some 2 := by
  decide +kernel

/-- The occurrences at which the prover under its lines asked a private coin. -/
def askedAt (L : Lines deployVocab) (witness statement : Nat) : Option (List (List Frame)) :=
  (schnorrInputs L.entry.ins witness statement).map fun ins =>
    (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).2.filterMap fun
      | .owned _ _ at_ _ _ => some at_.path
      | _ => none

/-- **The retry around the transcript and the transport.** The proof is the deployed prover's,
so what the failed attempt absorbed and wrote is not in it; and the prover asked its private
coin twice, under the frames of the attempts `0` and `1`. -/
theorem lines_retried :
    toyRow admittedSuite retryPlainDecl retryPlainDeployed = true ∧
    askedAt ((Declaration.resolve deployEncoder admittedSuite retryPlainDecl).toOption.join.get
        (by decide +kernel)) 7 13 = some [[.attempt ⟨409⟩ 0], [.attempt ⟨409⟩ 1]] := by
  decide +kernel

/-- Two laws of one type, each derived by the suite's member for the law. -/
theorem lines_two_laws_honest :
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder admittedTwoLaw twoLawDecl twoLawDeployed
      (fun _ _ => none) (fun _ _ => none) 4 4 = true := by
  decide +kernel

/-- A suite that gives both laws one member, whose row a lookup that ignored the law would also
pass (the members exchanged are in `lines_two_laws_exchanged`). -/
theorem lines_two_laws_swapped :
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder admittedTwoLaw twoLawSwappedDecl
      twoLawSwappedDeployed (fun _ _ => none) (fun _ _ => none) 4 4 = true := by
  decide +kernel

/-- **A carried coin that differs from the derived one is refused by the comparison**, whatever
the verifier's equation would say: at the witness `2` the proofs are `[9, 10, 3]` and
`[10, 3]`, and with the carried challenge `10` changed to `0` the verifier under its lines
rejects at the told occurrence under the transport's key, the coin's key `13` under the
verifier's key of the transcript and then the transport's. A unit after a proof that is read
whole is refused when the proof is opened, at the transport's key. -/
theorem lines_coin_refused :
    linedStop ((Declaration.resolve deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
        (by decide +kernel)) 4 [9, 0, 3] =
      some (.declared .reject ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩) ∧
    linedStop ((Declaration.resolve deployEncoder admittedSuite schnorrCompactDecl).toOption.join.get
        (by decide +kernel)) 4 [0, 3] =
      some (.declared .reject ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩) ∧
    linedStop ((Declaration.resolve deployEncoder admittedSuite schnorrCompactDecl).toOption.join.get
        (by decide +kernel)) 4 [10, 3, 0] =
      some (.declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩) := by
  decide +kernel

theorem lines_retried_compact_row :
    toyRow admittedSuite retryCompactDecl retryCompactDeployed = true := by
  decide +kernel

theorem lines_retried_compact_row_alt :
    toyRowAt admittedSuite retryCompactDecl retryCompactDeployed 2 4 = true := by
  decide +kernel

/-- An interactive scheme has no lines, and a declaration that the resolution refuses has
none. -/
theorem lines_none_or_refused :
    (Declaration.resolve deployEncoder admittedSuite interactiveDecl).toOption.map (·.isNone) =
      some true ∧
    (Declaration.resolve deployEncoder admittedSuite
      { schnorrDecl with entry := ⟨999⟩ }).toOption.isNone = true := by
  decide +kernel

end Zkc.Core.Tests.Deployment
