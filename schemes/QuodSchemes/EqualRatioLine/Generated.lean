module

public import QuodSchemes.EqualRatioLine.Spec
public import QuodLibrary.Transport.Wrapper
public import Quod.Datum.Equality

/-!
# The generated programs of equal ratio over the line

Projection of the protocol gives three programs: the verifier's live program, which receives the
commitment, draws the coin and receives the response, and which the hearer calls at the claim; the
decision, which takes the three out of the transcript and runs the check on them; and the
prover's program, which samples a nonce, says the commitment, awaits the coin and says the
response. Each is written out here, with the declarations that it mentions in its header, and that
projection gives it is decided by the kernel. They mention nothing but the field and its
operations, so they are the same at every width of the slot.

The scheme's verifier and prover are what the line's reader reads the deployment into: the wrapper
of the line around the hearer and the decision (`verifierCode`), and the line's sender around the
prover's program (`proverCode`), which leaves the sample of the nonce to its caller. The two hold
the width, and take a tag, the claim, and the bytes of a proof or the witness, which is a field
element (`inputs`, `proverInputs`).
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibrary.Arithmetic (field)

@[expose] public section

/-! ## The types that the programs name -/

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The type of a claim, as the text has it: four field elements. -/
abbrev claimTy : Ty := Exchange.description.signature.claim

/-- The type of a commitment: two field elements. -/
abbrev commitTy : Ty := .tuple [field, field]

/-- The transcript, as the protocol gives it: the commitment, the coin and the response. -/
abbrev transcriptTy : Ty := Exchange.description.signature.transcript

/-! ## The programs -/

/-- What a role's program gives: the transcript, its output and the result of its role. -/
def endTy : Ty := .tuple [transcriptTy, unit, .tuple [unit]]

/-- The header of a program that names the field and does not compute in it. -/
def naming : Vocabulary := { equal_ratio_line.vocabulary with functions := [] }

/-- The verifier's live program: of the claim and no witness, at the addresses of the two roles, it
receives the commitment, draws the coin and receives the response. -/
def listener : Def where
  vocabulary := naming
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [claimTy, unit], endTy, ⟨[Core.coin.key, Core.receive.key], []⟩⟩
  body := .mk [
    .op commitTy Core.receive.key ⟨[], [commitTy]⟩ [],
    .op field Core.coin.key ⟨[], [field]⟩ [],
    .op field Core.receive.key ⟨[], [field]⟩ [],
    .compute unit (.tuple []),
    .compute transcriptTy (.tuple [3, 2, 1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute endTy (.tuple [1, 2, 0])] 0

/-- The hearer: the verifier's live program at the claim, no witness and the positions of the two
roles, of which it gives the transcript. -/
def hearer : Def where
  vocabulary := naming
  families := []
  interfaces := []
  slots := [listener.signature]
  packages := []
  signature := ⟨0, [claimTy], transcriptTy, ⟨[Core.coin.key, Core.receive.key], []⟩⟩
  body := .mk [
    .compute unit (.tuple []),
    .call endTy 0 [.literal 0, .literal 1] [1, 0],
    .compute transcriptTy (.project 0 0)] 0

/-- The decision: it takes the commitment, the coin and the response out of the transcript, checks
them against the claim, and rejects where the check fails. -/
def decision : Def where
  vocabulary := naming
  families := []
  interfaces := []
  slots := [check.code.signature]
  packages := []
  signature := ⟨0, [claimTy, transcriptTy], unit, ⟨[], []⟩⟩
  body := .mk [
    .compute commitTy (.project 0 0),
    .compute field (.project 1 1),
    .compute field (.project 2 2),
    .call .bool 0 [] [4, 2, 1, 0],
    .branch unit .boolean 0 [
      .mk [.exit .reject, .branch unit .variant 0 []] 0,
      .mk [.compute unit (.tuple [])] 0],
    .compute unit (.tuple [])] 0

/-- The prover's program, of the claim and the witness, at the addresses of the two roles: it
samples a nonce, says the commitment, awaits the coin and says the response. -/
def speaker : Def where
  vocabulary := equal_ratio_line.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [claimTy, field], endTy,
    ⟨[Core.sample.key, Core.send.key, Core.getCoin.key], []⟩⟩
  body := .mk [
    .op field Core.sample.key ⟨[], [field]⟩ [],
    .compute field (.project 2 0),
    .compute field (.project 3 1),
    .compute field (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
    .compute field (.function key% "field.mul" ⟨[], []⟩ [3, 1]),
    .compute commitTy (.tuple [1, 0]),
    .op unit Core.send.key ⟨[], [commitTy]⟩ [0],
    .op field Core.getCoin.key ⟨[], [field]⟩ [],
    .compute field (.function key% "field.mul" ⟨[], []⟩ [0, 8]),
    .compute field (.function key% "field.add" ⟨[], []⟩ [8, 0]),
    .op unit Core.send.key ⟨[], [field]⟩ [0],
    .compute unit (.tuple []),
    .compute transcriptTy (.tuple [6, 4, 2]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute endTy (.tuple [1, 2, 0])] 0

/-- The programs in hand. -/
def linkedListener : Resolved := .mk listener 0 [] [] [] []
@[inherit_doc linkedListener]
def linkedHearer : Resolved := .mk hearer 0 [] [] [(linkedListener, [])] []
@[inherit_doc linkedListener]
def linkedDecision : Resolved := .mk decision 0 [] [] [(check.linked, [])] []
@[inherit_doc linkedListener]
def linkedSpeaker : Resolved := .mk speaker 0 [] [] [] []

/-! ## Projection gives these programs

What projection emits depends on no vocabulary, and is decided once. Each program is emitted with
the header of the protocol, and a live program with the slot of the check, which it does not call.
Restriction drops that slot and the declarations that a program does not mention. That what is
emitted is checked code in the scheme's vocabulary is so at every width. -/

/-- The verifier's live program as it is emitted. -/
def emittedListener : Resolved :=
  .mk { listener with
    vocabulary := equal_ratio_line.vocabulary
    slots := [check.code.signature] } 0 [] [] [(check.linked, [])] []

/-- The decision as it is emitted. -/
def emittedDecision : Resolved :=
  .mk { decision with vocabulary := equal_ratio_line.vocabulary } 0 [] [] [(check.linked, [])] []

/-- The prover's program as it is emitted. -/
def emittedSpeaker : Resolved :=
  .mk { speaker with slots := [check.code.signature] } 0 [] [] [(check.linked, [])] []

/-- What projection emits, restricted, is the program at every vocabulary in which what is emitted
is checked code. -/
private theorem program_of_emitted {v : Vocabulary} {asked : Request} {emitted code : Resolved}
    (emits : (Exchange.linked.emit asked).toOption = some emitted)
    (checked : emitted.checked v = true)
    (restricted : emitted.restrict = code) : Exchange.linked.roleProgram? v asked = some code := by
  unfold ResolvedDescription.roleProgram? ResolvedDescription.program?
  rw [emits]
  simp [checked, restricted]

variable (width : Nat)

theorem listener_generated :
    Exchange.linked.roleProgram? (vocabulary width) (.live [1]) = some linkedListener :=
  program_of_emitted (emitted := emittedListener) (by decide +kernel) rfl (by decide +kernel)

theorem decision_generated :
    Exchange.linked.roleProgram? (vocabulary width) .decide = some linkedDecision :=
  program_of_emitted (emitted := emittedDecision) (by decide +kernel) rfl (by decide +kernel)

theorem speaker_generated :
    Exchange.linked.roleProgram? (vocabulary width) (.live [0]) = some linkedSpeaker :=
  program_of_emitted (emitted := emittedSpeaker) (by decide +kernel) rfl (by decide +kernel)

theorem hearer_generated : Exchange.linked.hearer? (vocabulary width) = some linkedHearer := by
  unfold ResolvedDescription.hearer?
  rw [show Exchange.linked.passive = true by decide +kernel,
    show Exchange.linked.source.signature.verifiers = [1] from rfl, listener_generated]
  rfl

/-- The stage is checked in the scheme's vocabulary at every width. -/
theorem stage_checked : Exchange.linked.checked (vocabulary width) = true := by
  change ((vocabulary width).holds equal_ratio_line.vocabulary &&
    passed Exchange.description.check &&
    Exchange.description.fits (vocabulary width) 0 [] [] [(check.linked, [])] [] [] &&
    checkedAll (vocabulary width) false [(check.linked, [])] && true &&
    fillersMakeNoHandle [(check.linked, [])] && true && true) = true
  rw [show passed Exchange.description.check = true by decide +kernel]
  rfl

/-! ## The scheme's programs -/

/-- The verifier at a width: the wrapper of the line, at the scheme's purpose and one slot of that
many bytes, around the hearer and the decision. -/
def verifierCode : Resolved :=
  lineEntry purpose 0 width 1 linkedHearer linkedDecision 0 [claimTy, transcriptTy, unit] []

/-- The prover at a width: the sender of the line at the root of the verifier, around the prover's
program, whose sample it leaves to its caller. -/
def proverCode : Resolved :=
  senderInstance (lineRoot purpose) 0 width 1 linkedSpeaker 0 2 [claimTy, field, endTy]
    [Core.sample.key]

variable (size : Nat)

/-- The scheme's hearer, at every width and number of elements. -/
theorem scheme_hearer : (scheme width size).hearer (vocabulary width) = some linkedHearer := by
  simp only [CheckedScheme.hearer, CheckedScheme.claimStage, scheme, Line.stages,
    List.getLast?_singleton, Option.bind_some, hearer_generated]

/-- The scheme's decision, at every width and number of elements. -/
theorem scheme_decision :
    (scheme width size).decision (vocabulary width) = some linkedDecision := by
  simp only [CheckedScheme.decision, CheckedScheme.claimStage, scheme, Line.stages,
    List.getLast?_singleton, Option.bind_some, decision_generated]

/-- The program of the scheme's speaking group, at every width and number of elements. -/
theorem scheme_speaker : (scheme width size).speaker (vocabulary width) = some linkedSpeaker := by
  simp only [CheckedScheme.speaker, CheckedScheme.claimStage, scheme, Line.stages,
    List.getLast?_singleton, Option.bind_some,
    show CheckedScheme.speakers Exchange.linked.source.signature = [0] from rfl, speaker_generated]

variable {width} {deployments : Deployments}
  (read : deployments.reader? (deployment width) = some (lineReader width 1))
include read

/-- **The scheme's verifier**, at a registry that reads its deployment with the line's reader. -/
theorem verifier_generated :
    (scheme width size).verifier (vocabulary width) deployments = some (verifierCode width) := by
  unfold CheckedScheme.verifier Deployments.verifier
  rw [scheme_hearer, scheme_decision]
  simp only [show (scheme width size).deployment = deployment width from rfl, read]
  rfl

/-- **The scheme's prover**, at a registry that reads its deployment with the line's reader. -/
theorem prover_generated :
    (scheme width size).prover (vocabulary width) deployments = some (proverCode width) := by
  unfold CheckedScheme.prover Deployments.prover
  rw [scheme_decision, scheme_speaker]
  simp only [show (scheme width size).deployment = deployment width from rfl, read]
  rfl

/-- The types of the games at the scheme: the claim, the bytes of a proof, and a field element as
the witness. -/
theorem inputs : (scheme width size).inputs (vocabulary width) deployments =
    some ⟨claimTy.eval [] [] [], .bytes, field.eval [] [] []⟩ := by
  unfold CheckedScheme.inputs
  rw [verifier_generated size read]
  rfl

/-- The types of the prover are those of the games. -/
theorem proverInputs : (scheme width size).proverInputs (vocabulary width) deployments =
    some ⟨claimTy.eval [] [] [], .bytes, field.eval [] [] []⟩ := by
  unfold CheckedScheme.proverInputs
  rw [inputs size read, prover_generated size read]
  rfl

end

end QuodSchemes.EqualRatioLine
