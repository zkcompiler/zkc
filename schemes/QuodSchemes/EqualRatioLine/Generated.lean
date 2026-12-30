module

public import QuodSchemes.EqualRatioLine.Spec
public import Demonstrandum.Bridge.Goal.Generated

/-!
# The generated programs of equal ratio over the line

Projection of the protocol gives three programs: the verifier's live program, which receives the
commitment, draws the coin and receives the response, and which the hearer calls at the claim; the
decision, which takes the three out of the transcript and runs the check on them; and the
prover's program, which samples a nonce, says the commitment, awaits the coin and says the
response. The hearer, the decision and the prover's program are defined as what projection gives in
the vocabulary of the text. Projection gives the same three in the scheme's vocabulary at every
width of the slot (`stagePrograms`), since they mention nothing but the field and its operations. No
program is written out: `Code` proves what each of them does.

The scheme's verifier and prover are what the deployment over the line makes of these programs
(`QuodSchemes.EqualRatioLine.programs`): the wrapper of the line around the hearer and the decision
(`verifierCode`), and the line's sender around the prover's program (`proverCode`), which leaves the
sample of the nonce to its caller. The two hold the width.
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

/-- What a role's program gives: the transcript, its output and the result of its role. -/
def endTy : Ty := .tuple [transcriptTy, unit, .tuple [unit]]

/-! ## The programs that projection gives

The three definitions are irreducible, since the elaborator would run projection wherever it opens
one. A proof computes the program with `cbv`, and decides a fact of it with the kernel. -/

/-- The hearer of the scheme: the live program of the protocol's verifier, called at the claim. -/
@[irreducible] def hearer : Resolved :=
  (Exchange.linked.hearer? equal_ratio_line.vocabulary).get (by decide +kernel)

/-- The decision of the scheme. -/
@[irreducible] def decision : Resolved :=
  (Exchange.linked.roleProgram? equal_ratio_line.vocabulary .decide).get (by decide +kernel)

/-- The program of the scheme's speaking group, the prover. -/
@[irreducible] def speaker : Resolved :=
  (Exchange.linked.roleProgram? equal_ratio_line.vocabulary (.live [0])).get (by decide +kernel)

/-- The hearer receives and draws, and performs nothing else. -/
theorem hearer_keys : hearer.signature.interface.keys ⊆ [Core.coin.key, Core.receive.key] := by
  decide +kernel

/-- The decision performs nothing: the verifier asks no kind of oracle message. -/
theorem decision_keys : decision.signature.interface.keys = [] := by
  decide +kernel

/-- What the prover's program takes, gives and performs: the claim and a field element, at the
addresses of the two roles; the transcript with its output and the result of its role; a sample, the
saying of a value and the hearing of a coin. -/
theorem speaker_signature : speaker.signature = ⟨2, [claimTy, field], endTy,
    ⟨[Core.sample.key, Core.send.key, Core.getCoin.key], []⟩⟩ := by
  decide +kernel

variable (width : Nat)

/-- **Projection gives these programs** in the scheme's vocabulary at every width. -/
theorem stagePrograms :
    StagePrograms (vocabulary width) Exchange.linked hearer decision speaker :=
  ⟨by cbv, by cbv, by cbv⟩

/-- The stage is checked in the scheme's vocabulary at every width. -/
theorem stage_checked : Exchange.linked.checked (vocabulary width) = true := by
  cbv

/-! ## The scheme's programs -/

/-- The verifier at a width: the wrapper of the line, at the scheme's purpose and one slot of that
many bytes, around the hearer and the decision. -/
def verifierCode : Resolved :=
  lineInstance (lineRoot purpose) 0 width 1 hearer decision 0 [claimTy, transcriptTy, unit]

/-- The prover at a width: the sender of the line at the root of the verifier, around the prover's
program, whose sample it leaves to its caller. -/
def proverCode : Resolved :=
  senderInstance (lineRoot purpose) 0 width 1 speaker 0 2 [claimTy, field, endTy]
    [Core.sample.key]

/-- The line makes this prover of the prover's program. -/
theorem proverCode_inHand :
    lineProver purpose 0 width 1 Exchange.description.signature speaker =
      some (proverCode width) := by
  rw [lineProver, leftOf, speaker_signature]
  rfl

end

end QuodSchemes.EqualRatioLine
