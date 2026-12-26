module

public import QuodLibrary.Transport.Datum
public import Demonstrandum.Statement.Deployment
public import Quod.Datum.Deployment
public import Demonstrandum.Semantics.Spec.Format

/-!
# The wrapper of the line at the root of its deployment, and the reader of the line

This module holds what a statement over the line reads of the line's unit beyond its meanings:
the wrapper in hand at the root of its deployment and the reader of the deployment. It imports
no writer of canonical bytes, and nothing of the laws, the theory or the bridges.

**The root.** The root of a deployment of the wrapper is its purpose, the bytes that its author
chooses (`lineRoot`), and holds nothing of the code, the profile or the sizes. So two
deployments at one purpose start their lines from the same root. What tells two verifiers apart
on the line is the tag, which whoever runs the code passes: the line holds the frame of the tag
after the root, and the games let the player choose it. The tag of a run of an instance is a digest
of the instance's digest, and so of the code (`Quod.Datum.runTag`).
Owed and not stated: that a purpose belongs to one scheme, which nothing here checks.

**The reader.** The reader of the line's unit at a width and a capacity of the seed
(`lineReader`) reads a deployment over the line at those sizes with no provider
(`lineDeployment`): its verifier is the wrapper at the root around the hearer and the decision
of a stage with no context (`lineEntry`); its prover is the sender at the same root around the
speaking group's program (`lineProver`), which runs the program, hears each coin as the wrapper
draws it, from the hash of the line by the same decoder, and says the chunks that the wrapper
hears; and its decoder draws the coin types that a slot of its width reduces to
(`Demonstrandum.coinReduces`). An author writes a deployment as other data, with the names of the
units and of what answers their operations (`Quod.Datum.DeploymentChoices`): `lineDeployment?` gives
the deployment over the line that it asks for.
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

/-! ## The reader of the line -/

/-- The deployment over the line at a purpose and a profile, as data: the coins of a block are
drawn from the slots of a seed of `capacity` slots of `width` bytes, frames are written in the
format of `profile`, and no kind of oracle message is given a provider. -/
def lineDeployment (purpose : List UInt8) (profile width capacity : Nat) : Deployment :=
  { coins := .line purpose ⟨profile, width, capacity⟩ }

/-- **The deployment over the line that choices ask for**, at a capacity of a block: the line at
their purpose and in their format, with slots of the one number that their transport takes. None for
another carrier, and none where messages of a kind are committed to. The uses of other units are no
part of this data. -/
def lineDeployment? (choices : DeploymentChoices) (capacity : Nat) : Option Deployment :=
  match choices.carrier, choices.commitments with
  | .line purpose ⟨_, _, [width], _⟩, [] =>
    some (lineDeployment purpose choices.format width capacity)
  | _, _ => none

/-- **The reader of the line's unit** at a width and a capacity of the seed. It reads a
deployment over the line at those sizes with no provider into the wrapper of the line around
the hearer and the decision of a stage with no context, at the stage's naturals and its types of
claim, transcript and output, the decision asking nothing besides; into the sender at the same
root around the speaking group's program (`lineProver`); and its decoder draws the coin types
that a slot of its width reduces to (`Demonstrandum.coinReduces`). -/
def lineReader (width capacity : Nat) : DeploymentReader where
  reads := fun deployment =>
    match deployment with
    | ⟨.line _ ⟨_, width', capacity'⟩, []⟩ => width' == width && capacity' == capacity
    | _ => false
  verifier := fun _ deployment context signature hearing decision =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, []⟩ =>
      if context.isEmpty then
        some (lineEntry purpose profile width capacity hearing decision signature.naturals
          [signature.claim, signature.transcript, signature.output] [])
      else none
    | _ => none
  prover := fun _ deployment context signature _ speaker =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, []⟩ =>
      if context.isEmpty then
        lineProver purpose profile width capacity signature speaker
      else none
    | _ => none
  decodes := fun _ sizes type => coinReduces sizes width type

end

end QuodLibrary.Transport
