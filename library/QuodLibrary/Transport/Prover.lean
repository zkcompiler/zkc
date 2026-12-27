module

public import QuodLibrary.Transport.Line
public import QuodLibrary.Transport.Sender

/-!
# The prover of a scheme deployed over the line

What the statement layer computes of a scheme deployed over the line and of its prover is one
structure of facts of data (`LineProved`, over `LineDeployed`): beside those of the verifier, the
program that projection gives of the roles that speak, what it takes, that its witness is the
relation's and has a value, and the keys of its interface. From it follow the generated prover
(`LineProved.prover`), its calling convention (`LineProved.convention`) and that the program of the
roles that speak only says values, hears coins and samples (`LineProved.speaks`).

No goal is stated here. `QuodLibrary.Transport.Complete` proves the goal of completeness from the
record.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

@[expose] public section

variable {v : Vocabulary} {width capacity : Nat}

/-- **A scheme deployed over the line at a table, with its prover**: a scheme deployed over the
line (`LineDeployed`) whose claim's stage has a speaking group. Projection gives the group's
program, of the claim and one witness, which at the scheme's naturals has the type of the relation's
and a value; and the program's interface has the saying of a value, the hearing of a coin and the
sample, and nothing else. Each field is a fact of data. -/
structure LineProved (deployments : Deployments)
    (a : OracleTable v ByteArray (Seed width capacity)) (scheme : CheckedScheme)
    (purpose : List UInt8) (profile : Nat) (stage : ResolvedDescription)
    (hearing decision speaker : Resolved) (claimSlot witnessSlot : Ty)
    (claim witness : GroundTy) : Prop
    extends LineDeployed deployments a scheme purpose profile stage hearing decision claim
      witness where
  /-- The program that projection gives of the stage's speaking group. -/
  spoke : scheme.speaker v = some speaker
  /-- The registry makes of the scheme the prover of the line around that program. -/
  made : scheme.prover v deployments =
    lineProver purpose profile width capacity stage.source.signature speaker
  /-- The honest run is offline. -/
  offline : scheme.deployment.coins ≠ .channel
  /-- The program takes the claim and one witness. -/
  shaped : speaker.signature.parameters = [claimSlot, witnessSlot]
  /-- The type of the witness is the program's at the scheme's naturals. -/
  known : witness = witnessSlot.eval scheme.naturals [] []
  /-- The type of the witness has a value. -/
  valued : witness.hasValue = true
  /-- The program's interface has the saying of a value, the hearing of a coin and the sample,
  and nothing else. -/
  sends : speaker.signature.interface.keys ⊆ [Core.send.key, Core.getCoin.key, Core.sample.key]

namespace LineProved

variable {deployments : Deployments} {a : OracleTable v ByteArray (Seed width capacity)}
  {scheme : CheckedScheme} {purpose : List UInt8} {profile : Nat} {stage : ResolvedDescription}
  {hearing decision speaker : Resolved} {claimSlot witnessSlot : Ty} {claim witness : GroundTy}

/-- The prover that the registry generates of a scheme deployed over the line is the
sender of the line around the speaking group's program, at the root of the scheme's verifier. -/
theorem proving (line :
    LineProved deployments a scheme purpose profile stage hearing decision speaker claimSlot
      witnessSlot claim witness) :
    scheme.prover v deployments =
      some (senderInstance (lineRoot purpose) profile width capacity speaker
        scheme.naturals.length stage.source.signature.roles.length
        [stage.source.signature.claim, witnessSlot, speaker.signature.result]
        (speaker.signature.interface.keys.filter (!Core.isInteraction ·))) := by
  rw [line.made, lineProver, line.shaped, line.counted]

/-- **The generated verifier and prover of a scheme deployed over the line**, as the game of
completeness reads them: the line draws its coins from the transcript, so the run is offline. -/
theorem prover (line :
    LineProved deployments a scheme purpose profile stage hearing decision speaker claimSlot
      witnessSlot claim witness) :
    scheme.GeneratedProver v deployments
      (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
        [stage.source.signature.claim, stage.source.signature.transcript,
          stage.source.signature.output] [])
      (senderInstance (lineRoot purpose) profile width capacity speaker
        scheme.naturals.length stage.source.signature.roles.length
        [stage.source.signature.claim, witnessSlot, speaker.signature.result]
        (speaker.signature.interface.keys.filter (!Core.isInteraction ·)))
      ⟨claim, .bytes, witness⟩ :=
  have types := senderInstance_types (lineRoot purpose) profile width capacity speaker
    scheme.naturals.length stage.source.signature.roles.length stage.source.signature.claim
    witnessSlot speaker.signature.result
    (speaker.signature.interface.keys.filter (!Core.isInteraction ·)) scheme.naturals
  line.verifier.prover line.proving line.offline
    (line.typed ▸ line.known ▸ types.1) types.2 line.valued

/-- **The calling convention of the prover** of a scheme deployed over the line: the types of the
games. -/
theorem convention (line :
    LineProved deployments a scheme purpose profile stage hearing decision speaker claimSlot
      witnessSlot claim witness) :
    scheme.proverInputs v deployments = some ⟨claim, .bytes, witness⟩ :=
  line.prover.convention

/-- The speaking group's program of a scheme deployed over the line only says values, hears
coins and samples, at every interpretation, naturals and arguments. -/
theorem speaks (line :
    LineProved deployments a scheme purpose profile stage hearing decision speaker claimSlot
      witnessSlot claim witness) (I : Interpretation v) (naturals : List Nat)
    (arguments : List (Val I.carrier)) :
    Effects.Only [Core.send.key, Core.getCoin.key, Core.sample.key]
      (meaning I speaker naturals arguments) :=
  (CheckedScheme.speaker_only I line.spoke naturals arguments).mono line.sends

end LineProved

end

end QuodLibrary.Transport
