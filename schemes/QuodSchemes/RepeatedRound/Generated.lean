module

public import QuodSchemes.RepeatedRound.Protocol
public import Demonstrandum.Bridge.Goal.Generated

/-!
# The generated programs of the repeated round

Projection of the loop gives three programs: the verifier's live program, which at each round
receives a natural and draws one, and which the hearer calls at the claim; the decision, which takes
the rounds out of the transcript, computes at each the claim that the round gives from the claim
carried, and checks that the last claim is true; and the prover's program, which at each round says
its natural and hears the verifier's. The hearer, the decision and the prover's program are defined
as what projection gives (`stagePrograms`). No program is written out: `Code` proves what each of
them means.

The scheme's verifier and prover are what the deployment over the line makes of these programs
(`QuodSchemes.RepeatedRound.programs`): the wrapper of the line around the hearer and the decision
(`verifierCode`), and the line's sender around the prover's program (`proverCode`). The two take the
count of rounds and the top value as naturals, so they are the same at every count and every top
value.
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodSchemes.RepeatedRound.Protocol (unit challenge)

@[expose] public section

/-! ## The types that the programs name -/

/-- The transcript, as the protocol gives it: at each round the two naturals. -/
abbrev transcriptTy : Ty := Repeated.description.signature.transcript

/-- What a role's program gives: the transcript, its output and the result of its role. -/
def endTy : Ty := .tuple [transcriptTy, unit, .tuple [unit]]

/-! ## The programs that projection gives

The three definitions are irreducible, since the elaborator would run projection wherever it opens
one. A proof decides a fact of the program with the kernel. -/

/-- The hearer of the scheme: the live program of the loop's verifier, called at the claim. -/
@[irreducible] def hearer : Resolved :=
  (Repeated.linked.hearer? vocabulary).get (by decide +kernel)

/-- The decision of the scheme. -/
@[irreducible] def decision : Resolved :=
  (Repeated.linked.roleProgram? vocabulary .decide).get (by decide +kernel)

/-- The program of the scheme's speaking group, the prover. -/
@[irreducible] def speaker : Resolved :=
  (Repeated.linked.roleProgram? vocabulary (.live [0])).get (by decide +kernel)

/-- The hearer receives and draws, and performs nothing else. -/
theorem hearer_keys : hearer.signature.interface.keys ⊆ [Core.coin.key, Core.receive.key] := by
  decide +kernel

/-- The decision performs nothing: the verifier asks no kind of oracle message. -/
theorem decision_keys : decision.signature.interface.keys = [] := by
  decide +kernel

/-- What the prover's program takes, gives and performs: the claim and a natural below the size, at
the two naturals of the scheme and the addresses of the two roles; the transcript with its output
and the result of its role; the saying of a value and the hearing of a coin. -/
theorem speaker_signature : speaker.signature = ⟨4, [.bool, challenge 1], endTy,
    ⟨[Core.send.key, Core.getCoin.key], []⟩⟩ := by
  decide +kernel

/-- **Projection gives these programs** of the loop. -/
theorem stagePrograms : StagePrograms vocabulary Repeated.linked hearer decision speaker :=
  ⟨by cbv, by cbv, by cbv⟩

/-! ## The scheme's programs -/

/-- The verifier: the wrapper of the line, at the scheme's purpose and one slot of one byte, around
the hearer and the decision. -/
def verifierCode : Resolved :=
  lineInstance (lineRoot purpose) 0 1 1 hearer decision 2 [.bool, transcriptTy, unit]

/-- The prover: the sender of the line at the root of the verifier, around the prover's program. -/
def proverCode : Resolved :=
  senderInstance (lineRoot purpose) 0 1 1 speaker 2 2 [.bool, challenge 1, endTy] []

/-- The line makes this prover of the prover's program. -/
theorem proverCode_inHand :
    lineProver purpose 0 1 1 Repeated.description.signature speaker = some proverCode := by
  rw [lineProver, leftOf, speaker_signature]
  rfl

end

end QuodSchemes.RepeatedRound
