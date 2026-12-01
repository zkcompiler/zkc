import Zkc.Tests.Core.Deployment.LineHelpers

/-!
The lines of a scheme against the deployment's layers: on every fixture that has lines, the
prover under its lines gives the proof that the deployed prover gives, byte for byte, and the
two verifiers give one verdict on that proof and on each of eight changed proofs and statements.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- The derived Schnorr scheme, its session tagged, with application bytes, and the two
together: the transcript's start on each session. -/
theorem lines_schnorr :
    toyRow admittedSuite schnorrDecl schnorrDeployed = true ∧
    toyRow admittedSuite schnorrTaggedDecl schnorrTaggedDeployed = true ∧
    toyRow admittedSuite schnorrTaggedOtherAppDecl schnorrTaggedOtherAppDeployed = true ∧
    toyRow admittedSuite schnorrAppCtxDecl schnorrAppCtxDeployed = true := by
  decide +kernel

/-- The row is a comparison that can fail: the lines of one declaration against the deployment
of another, whose session differs, are no row. -/
theorem lines_row_fails :
    toyRow admittedSuite schnorrDecl schnorrTaggedDeployed = false ∧
    toyRow admittedSuite schnorrTaggedDecl schnorrDeployed = false := by
  decide +kernel

/-- Several public coins; an application twice; a loop; a choice; a chain of applications eight
deep. -/
theorem lines_shapes :
    toyRow admittedSuite multiDrawDecl multiDrawDeployed = true ∧
    toyRow admittedSuite doubleApplyDecl doubleApplyDeployed = true ∧
    toyRow admittedSuite loopSchnorrDecl loopSchnorrDeployed = true ∧
    toyRow admittedSuite branchingStreamingDecl branchingStreamingDeployed = true ∧
    toyRow admittedDag dagSchnorrDecl dagSchnorrDeployed = true := by
  decide +kernel

/-- An authored scheme: the transport alone. -/
theorem lines_authored : toyRow admittedSuite authoredDecl authoredDeployed = true := by
  decide +kernel

theorem lines_carried :
    toyRow admittedSuite schnorrCarriedDecl schnorrCarriedDeployed = true ∧
    toyRowAt admittedSuite schnorrCarriedDecl schnorrCarriedDeployed 2 4 = true ∧
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.resolve deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
          (by decide +kernel)) 7 13).map List.length = some 3 ∧
    linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.resolve deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
          (by decide +kernel)) 2 4 = some [9, 10, 3] := by
  decide +kernel

/-- A layout that recovers a message: the proof is the carried challenge and the response, the
verifier reads it whole and recovers the commitment from the statement and the two. At the
witness `2` the challenge is `10`. -/
theorem lines_compact :
    toyRow admittedSuite schnorrCompactDecl schnorrCompactDeployed = true ∧
    toyRowAt admittedSuite schnorrCompactDecl schnorrCompactDeployed 2 4 = true ∧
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

/-- The inputs of the second vocabulary's protocol. -/
def twoLawInputs (ins : List (LTy twoLawVocab)) (witness statement : Nat) :
    Option (HList (LVal twoLawModel) ins) :=
  match ins with
  | [⟨.fin 11, [0]⟩, ⟨.fin 11, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) .nil))
  | _ => none

/-- Two laws of one type, each derived by the suite's member for the law; and a suite that gives
both laws one member, whose row a lookup that ignored the law would also pass (the members
exchanged are in `lines_two_laws_exchanged`). -/
theorem lines_two_laws :
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder admittedTwoLaw twoLawDecl twoLawDeployed
      (fun _ _ => none) (fun _ _ => none) 4 4 = true ∧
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

theorem lines_retried_compact :
    toyRow admittedSuite retryCompactDecl retryCompactDeployed = true ∧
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
