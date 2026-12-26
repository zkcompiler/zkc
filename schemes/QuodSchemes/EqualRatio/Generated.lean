module

public import QuodSchemes.EqualRatio.Spec
public import Quod.Datum.Equality

/-!
# The generated programs of equal ratio

Projection of the protocol gives three programs: the verifier's live program, which receives the
proof, and which the hearer calls at the claim; the decision, which takes the proof out of the
transcript and runs the check of a proof on it; and the prover's program, which draws, asks and
says the proof. Each is written out here, with the declarations that it mentions in its header,
and the kernel decides that projection gives it. The
scheme's verifier and prover are the wrappers over them that the statement layer's reader of the
transcript reads the deployment with no coin into, and the scheme is admitted at the registry of
the statement layer's readers, which is the registry of its assembly.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Hash (challenge claimTy commitTy)

@[expose] public section

/-- The transcript of the protocol: the proof. -/
def transcriptTy : Ty := .tuple [proofTy]

/-- The header of a program that names the field and neither computes in it nor asks. -/
def naming : Vocabulary := { vocabulary with functions := [], operations := [] }

/-- The header of a program that names the field and asks the challenge. -/
def asking : Vocabulary := { vocabulary with functions := [] }

/-- The header of a program that computes in the field. -/
def computing : Vocabulary := { vocabulary with operations := [] }

/-- The verifier's live program: of the claim and no witness, at the naturals of the protocol
and the addresses of the two roles, it receives the proof, and gives the transcript, its output
and the result of its role. -/
def listener : Def where
  vocabulary := naming
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [claimTy, unit], .tuple [transcriptTy, unit, .tuple [unit]],
    ⟨[Core.receive.key], []⟩⟩
  body := .mk [
    .op proofTy Core.receive.key ⟨[], [proofTy]⟩ [],
    .compute unit (.tuple []),
    .compute transcriptTy (.tuple [1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute (.tuple [transcriptTy, unit, .tuple [unit]]) (.tuple [1, 2, 0])] 0

/-- The hearer: the verifier's live program at the claim, no witness and the positions of the
two roles, of which it gives the transcript. -/
def hearer : Def where
  vocabulary := naming
  families := []
  interfaces := []
  slots := [listener.signature]
  packages := []
  signature := ⟨0, [claimTy], transcriptTy, ⟨[Core.receive.key], []⟩⟩
  body := .mk [
    .compute unit (.tuple []),
    .call (.tuple [transcriptTy, unit, .tuple [unit]]) 0 [.literal 0, .literal 1] [1, 0],
    .compute transcriptTy (.project 0 0)] 0

/-- The decision: it takes the proof out of the transcript, checks it, and rejects where the
check fails. -/
def decision : Def where
  vocabulary := asking
  families := []
  interfaces := []
  slots := [checkProof.signature]
  packages := []
  signature := ⟨0, [claimTy, transcriptTy], unit, ⟨[challenge.key], []⟩⟩
  body := .mk [
    .compute proofTy (.project 0 0),
    .call .bool 0 [] [2, 0],
    .branch unit .boolean 0 [
      .mk [.exit .reject, .branch unit .variant 0 []] 0,
      .mk [.compute unit (.tuple [])] 0],
    .compute unit (.tuple [])] 0

/-- The prover's program, at the naturals of the protocol and the addresses of its two roles:
it draws a nonce, computes the commitment, asks the challenge, computes the response, says the
proof, and gives the transcript, its output and the results of the roles. -/
def speaker : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [claimTy, field], .tuple [transcriptTy, unit, .tuple [unit]],
    ⟨[Core.sample.key, challenge.key, Core.send.key], []⟩⟩
  body := .mk [
    .op field Core.sample.key ⟨[], [field]⟩ [],
    .compute field (.project 2 0),
    .compute field (.project 3 1),
    .compute field (.function key% "field.mul" noStatics [2, 1]),
    .compute field (.function key% "field.mul" noStatics [3, 1]),
    .compute commitTy (.tuple [1, 0]),
    .op field challenge.key noStatics [7, 0],
    .compute field (.function key% "field.mul" noStatics [0, 7]),
    .compute field (.function key% "field.add" noStatics [7, 0]),
    .compute proofTy (.tuple [3, 0]),
    .op unit Core.send.key ⟨[], [proofTy]⟩ [0],
    .compute unit (.tuple []),
    .compute transcriptTy (.tuple [2]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute (.tuple [transcriptTy, unit, .tuple [unit]]) (.tuple [1, 2, 0])] 0

/-- The check of a proof as the decision holds it, with what each of its two definitions mentions in
its header. -/
def heldCheckProof : Resolved :=
  .mk { checkProof with vocabulary := asking } 0 [] []
    [(.mk { check with vocabulary := computing } 0 [] [] [] [], [])] []

def linkedListener : Resolved := .mk listener 0 [] [] [] []
def linkedHearer : Resolved := .mk hearer 0 [] [] [(linkedListener, [])] []
def linkedDecision : Resolved := .mk decision 0 [] [] [(heldCheckProof, [])] []
def linkedSpeaker : Resolved := .mk speaker 0 [] [] [] []

/-- The generated verifier: the decision, of a tag, the claim and the transcript. -/
def linkedVerify : Resolved := Deployment.directVerifier linkedDecision

/-- The prover: of a tag, the claim and the witness, the transcript of the prover's program at
the naturals of the protocol and the addresses of the two roles. -/
def prove : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [speaker.signature]
  packages := []
  signature := ⟨0, [.bytes, claimTy, field], transcriptTy, speaker.signature.interface⟩
  body := .mk [
    .call (.tuple [transcriptTy, unit, .tuple [unit]]) 0 [.literal 0, .literal 1] [1, 0],
    .compute transcriptTy (.project 0 0)] 0

/-- The generated prover. -/
def linkedProve : Resolved := .mk prove 0 [] [] [(linkedSpeaker, [])] []

/-! ## Projection gives these programs -/

theorem listener_generated :
    stage.roleProgram? vocabulary (.live [1]) = some linkedListener := by
  decide +kernel

theorem hearer_generated : stage.hearer? vocabulary = some linkedHearer := by
  decide +kernel

theorem decision_generated : stage.roleProgram? vocabulary .decide = some linkedDecision := by
  decide +kernel

theorem speaker_generated : stage.roleProgram? vocabulary (.live [0]) = some linkedSpeaker := by
  decide +kernel

/-! ## The scheme's programs -/

/-- The scheme's verifier is the one that the reader of the transcript reads the deployment with
no coin into, over the generated decision. -/
theorem verifier_generated (size : Nat) :
    (scheme size).verifier vocabulary Deployments.transcriptAndChannel = some linkedVerify := by
  simp only [CheckedScheme.verifier, CheckedScheme.hearer, CheckedScheme.decision,
    CheckedScheme.claimStage, scheme, List.getLast?_singleton, Option.bind_some,
    decision_generated, hearer_generated]
  rfl

/-- The scheme's prover is the one that the reader of the transcript reads the deployment with
no coin into, over the generated prover's program. -/
theorem prover_generated (size : Nat) :
    (scheme size).prover vocabulary Deployments.transcriptAndChannel = some linkedProve := by
  simp only [CheckedScheme.prover, CheckedScheme.decision,
    CheckedScheme.speaker, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, decision_generated]
  rw [show CheckedScheme.speakers stage.source.signature = [0] from rfl, speaker_generated]
  rfl

/-- The scheme is admitted: its one stage is typed, its verifier only hears, and it has the
shape of the games of the deployment with no coin. -/
theorem admitted (size : Nat) :
    (scheme size).admitted vocabulary Deployments.transcriptAndChannel = true := by
  change (CheckedScheme.mk [stage] linkedRelation .direct [] []).admitted vocabulary
    Deployments.transcriptAndChannel = true
  decide +kernel

end

end QuodSchemes.EqualRatio
