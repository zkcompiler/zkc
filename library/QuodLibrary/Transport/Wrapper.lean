module

public import QuodLibrary.Transport.Datum
public import Quod.Codec.Resolved
public import Demonstrandum.Statement.Deployment
public import Demonstrandum.Semantics.Spec.Format

/-!
# The wrapper of the line at the root of its deployment, and the reader of the line

This module holds what a statement over the line reads of the line's unit beyond its meanings:
the wrapper in hand at the root of its deployment and the reader of the deployment. The wrapper
computes its root from the canonical bytes of the code that it links, so the module imports the
writer of canonical bytes (`Quod.Codec`); it imports nothing of the laws, the theory or the
bridges.

**The root.** The root of a deployment of the wrapper is the frames of the fields of its public
specification, in order (`lineFields`): the version of the encoding, the canonical bytes of the
wrapper in hand with no root in it (`Quod.Datum.Resolved.write`), the profile of the formats,
the sizes (the frames of the width and the capacity of the seed and of the number of naturals),
no setup, and the purpose (`lineRoot`). A frame is the canonical bytes of a sequence of bytes,
its length and then its bytes (`Quod.Datum.Bytes.writeBytes`). The root is built before it is
embedded, so it is no digest of a verifier that holds it. That it is the root of a public
specification in the sense of the theory (`Demonstrandum.Public.root`), and so tells two
purposes and two decisions apart, is proved where the bridges are read
(`QuodLibrary.Transport.Entry`).

**The reader.** The reader of the line's unit at a width and a capacity of the seed
(`lineReader`) reads a deployment over the line at those sizes with no provider
(`lineDeployment`): its verifier is the wrapper at the root around the hearer and the decision
of a stage with no context (`lineEntry`); its prover is the sender at the same root around the
speaking group's program (`lineProver`), which runs the program, hears each coin as the wrapper
draws it, from the hash of the line by the same decoder, and says the chunks that the wrapper
hears; and its decoder draws the coin types of which a slot holds the bytes (`lineSupports`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum
open Quod.Datum.Bytes (writeNatural writeBytes)

@[expose] public section

/-! ## The root and the wrapper in hand -/

/-- The version of the encoding of the line. -/
def lineVersion : List UInt8 := [1]

/-- The sizes of a deployment of the wrapper: the frames of the width and the capacity of the
seed and of the number of naturals. -/
def lineSizes (width capacity naturals : Nat) : List UInt8 :=
  [writeNatural width, writeNatural capacity, writeNatural naturals].flatMap writeBytes

/-- The fields of the public specification of a deployment of the wrapper, in order: the
version, the canonical bytes of the wrapper in hand with no root in it, the profile, the sizes,
no setup, and the purpose. -/
def lineFields (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : List (List UInt8) :=
  [lineVersion,
    (lineInstance ByteArray.empty profile width capacity hearing decision naturals families
      queries).write,
    writeNatural profile, lineSizes width capacity naturals, [], purpose]

/-- The root of a deployment of the wrapper: the frames of the fields of its public
specification. -/
def lineRoot (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : ByteArray :=
  ⟨((lineFields purpose profile width capacity hearing decision naturals families
    queries).flatMap writeBytes).toArray⟩

/-- The verifier in hand: the wrapper at the root that it computes from what it links. -/
def lineEntry (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : Resolved :=
  lineInstance
    (lineRoot purpose profile width capacity hearing decision naturals families queries)
    profile width capacity hearing decision naturals families queries

/-- The sender in hand: the sender at the root of the verifier that the deployment gives around
the hearer and the decision, with the speaking group's program, of the claim and one witness.
The speaking group's operations that are no interaction are left to the sender's caller. None
where the program takes other than the claim and one witness. -/
def lineProver (purpose : List UInt8) (profile width capacity : Nat)
    (signature : DescriptionSignature) (hearing decision speaker : Resolved) : Option Resolved :=
  match speaker.signature.parameters with
  | [_, witnessType] =>
    some (senderInstance
      (lineRoot purpose profile width capacity hearing decision signature.naturals
        [signature.claim, signature.transcript, signature.output] [])
      profile width capacity speaker signature.naturals signature.roles.length
      [signature.claim, witnessType, speaker.signature.result]
      (speaker.signature.interface.keys.filter (!Core.isInteraction ·)))
  | _ => none

/-! ## The reader of the line -/

/-- The deployment over the line at a purpose and a profile, as data: the coins of a block are
drawn from the slots of a seed of `capacity` slots of `width` bytes, frames are written in the
format of `profile`, and no kind of oracle message is given a provider. -/
def lineDeployment (purpose : List UInt8) (profile width capacity : Nat) : Deployment :=
  { coins := .line purpose ⟨profile, width, capacity⟩ }

mutual

/-- The bytes of one slot that the line's reader of coins (`Demonstrandum.slotCoin`) takes for
a coin of a type, where the type fixes them: a byte for a Boolean, the bytes of the bits below
a positive bound, the sum over a sequence or a tuple. None where the reader reads no coin of
the type (a natural, bytes, a variant, a handle and a bound of zero), and at a primitive coin
type, which the reader reads by its format: the model fixes the format, and the deployment
names no width of it, so the line does not support it. -/
def slotBytes : GroundTy → Option Nat
  | .bool => some 1
  | .bounded bound => if bound = 0 then none else some ((bitLength (bound - 1) + 7) / 8)
  | .sequence length item =>
    (List.finRange length).foldr
      (fun position total => do pure ((← slotBytes (item position)) + (← total))) (some 0)
  | .tuple items => slotBytesAll items
  | .nat | .bytes | .primitive _ | .variant _ | .handle _ _ _ => none
termination_by structural type => type

/-- The bytes of one slot that the line's reader takes for a tuple of coins, one after another. -/
def slotBytesAll : List GroundTy → Option Nat
  | [] => some 0
  | type :: rest => do pure ((← slotBytes type) + (← slotBytesAll rest))
termination_by structural types => types

end

/-- The coin types that the line supports at a width of slot: those of which the reader takes
at most the bytes of one slot. -/
def lineSupports (width : Nat) (type : GroundTy) : Bool :=
  (slotBytes type).any (· ≤ width)

/-- **The reader of the line's unit** at a width and a capacity of the seed. It reads a
deployment over the line at those sizes with no provider into the wrapper of the line around
the hearer and the decision of a stage with no context, at the stage's naturals and its types of
claim, transcript and output, the decision asking nothing besides; into the sender at the same
root around the speaking group's program (`lineProver`); and its decoder draws the coin types
that the line supports at the width of its slots (`lineSupports`). -/
def lineReader (width capacity : Nat) : DeploymentReader where
  reads := fun deployment =>
    match deployment with
    | ⟨.line _ ⟨_, width', capacity'⟩, []⟩ => width' == width && capacity' == capacity
    | _ => false
  verifier := fun deployment context signature hearing decision =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, []⟩ =>
      if context.isEmpty then
        some (lineEntry purpose profile width capacity hearing decision signature.naturals
          [signature.claim, signature.transcript, signature.output] [])
      else none
    | _ => none
  prover := fun deployment context signature hearing decision speaker =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, []⟩ =>
      if context.isEmpty then
        lineProver purpose profile width capacity signature hearing decision speaker
      else none
    | _ => none
  decodes := fun _ type => lineSupports width type

/-- The registry of deployments of an assembly whose units supply the reader of the line at a
width and a capacity, and no other: the statement layer's readers and the line's. -/
def lineDeployments (width capacity : Nat) : Deployments :=
  .ofReaders [lineReader width capacity]

end

end QuodLibrary.Transport
