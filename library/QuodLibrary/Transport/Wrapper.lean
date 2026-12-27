module

public import QuodLibrary.Transport.Datum
public import Demonstrandum.Statement.Deployment
public import Demonstrandum.Semantics.Spec.Format

/-!
# The wrapper of the line at the root of its deployment, and the deployment over the line

This module holds what a statement over the line reads of the line's unit beyond its meanings:
the wrapper in hand at the root of its deployment, and the deployment. It imports no writer of
canonical bytes, and nothing of the laws, the theory or the bridges.

**The root.** The root of a deployment of the wrapper is its purpose, the bytes that its author
chooses (`lineRoot`), and holds nothing of the code, the profile or the sizes. So two
deployments at one purpose start their lines from the same root. What tells two verifiers apart
on the line is the tag, which whoever runs the code passes: the line holds the frame of the tag
after the root, and the games let the player choose it. The tag of a run of an instance is a digest
of the instance's digest, and so of the code (`Quod.Datum.runTag`).
Owed and not stated: that a purpose belongs to one scheme, which nothing here checks.

**The deployment.** `lineDeployment` is the deployment over the line at a purpose, a profile and the
width and the capacity of a seed, as the statement of a goal reads one (`Demonstrandum.Deployment`).
Its verifier is the wrapper at the root around the hearer and the decision of a stage with no
context (`lineEntry`). Its prover is the sender at the same root around the speaking group's program
(`lineProver`), which runs the program, hears each coin as the wrapper draws it, from the hash of
the line by the same decoder, and says the chunks that the wrapper hears. It draws the coin types
that a slot of its width reduces to (`Demonstrandum.coinReduces`), and commits to no kind of oracle
message. An author writes a deployment as other data, with the names of the units
(`Quod.Datum.DeploymentChoices`). What a catalogue that holds the line's unit makes of choices over
the line alone is this deployment (`QuodLibrary.Transport.deployment_of_line`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

@[expose] public section

/-! ## The root and the wrapper in hand -/

/-- The root of a deployment of the wrapper: the bytes of its purpose. -/
def lineRoot (purpose : List UInt8) : ByteArray :=
  ⟨purpose.toArray⟩

/-- The verifier in hand: the wrapper at the root of its purpose. -/
def lineEntry (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : Resolved :=
  lineInstance (lineRoot purpose) profile width capacity hearing decision naturals families queries

/-- The sender in hand: the sender at the root of the purpose, where the verifier starts its line
too, with the speaking group's program, of the claim and one witness.
The speaking group's operations that are no interaction are left to the sender's caller. None
where the program takes other than the claim and one witness. -/
def lineProver (purpose : List UInt8) (profile width capacity : Nat)
    (signature : DescriptionSignature) (speaker : Resolved) : Option Resolved :=
  match speaker.signature.parameters with
  | [_, witnessType] =>
    some (senderInstance (lineRoot purpose) profile width capacity speaker signature.naturals
      signature.roles.length
      [signature.claim, witnessType, speaker.signature.result]
      (speaker.signature.interface.keys.filter (!Core.isInteraction ·)))
  | _ => none

/-! ## The deployment over the line -/

/-- **The deployment over the line** at a purpose, a profile and the width and the capacity of a
seed, where a primitive type has as many values as `sizes` says. Of a stage with no context it makes
the wrapper of the line around the hearer and the decision, at the stage's naturals and its types of
claim, transcript and output, the decision asking nothing besides; and the sender at the same root
around the speaking group's program (`lineProver`). It draws at most `capacity` coins to a block, of
the types that a slot of its width reduces to (`Demonstrandum.coinReduces`).

The admission of a scheme takes `sizes` as they are given: at other numbers than those of the model
that a goal is stated at, it can permit a coin that the slot does not give there. The two programs
are the same at any numbers. The instance of a scheme is made at the numbers of the assembly that
its choices mean (`Demonstrandum.CheckedScheme.deployedAt`). -/
def lineDeployment (purpose : List UInt8) (profile width capacity : Nat)
    (sizes : Key → Option Nat) : Deployment where
  verifier context programs :=
    if context.isEmpty then
      some (lineEntry purpose profile width capacity programs.hearer programs.decision
        programs.naturals [programs.claim, programs.transcript, programs.output] [])
    else none
  prover context signature _ speaker :=
    if context.isEmpty then lineProver purpose profile width capacity signature speaker else none
  capacity := some capacity
  decodes := coinReduces sizes width

end

end QuodLibrary.Transport
