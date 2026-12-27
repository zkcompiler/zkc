module

public import Quod.Datum.Scheme
public import Quod.Datum.Check.Code
public import Quod.Description.Role
public import Quod.Datum.Ground

/-!
# A deployment as data, and the readers that read it

**A deployment is data** (`Deployment`), keyed by what the description declares: where the
coins of a block of the claim's hearer come from (`BlockSource`: none, the proof being the
transcript given whole; the line, at a purpose and a profile; or a channel, over which the
verifier hears the prover as it speaks), and for each kind of oracle message that the stages
declare, the provider chosen for it (`ProviderChoice`). The author of a scheme writes this data
and nothing else of its deployment.

**A reader of deployments reads the data** (`DeploymentReader`): which deployments it reads,
and of one that it reads, the wrapper of the two programs of the claim's stage as one verifier,
the sender of the speaking group as one prover, and the coin types that its decoder draws. The
programs of a stage declare what they mention, so a reader is given the vocabulary of the scheme,
and finds in it the kinds of oracle message and what its own units declare. A
registry of deployments (`Deployments`) is readers, of which the first that reads a deployment
reads it; a deployment that no reader reads has no verifier, no prover and no coin.

The statement layer has two readers, named for what they read: the reader of the transcript
(`DeploymentReader.transcript`), whose verifier runs the decision on the transcript given whole,
before a setup and after one, and the reader of the channel (`DeploymentReader.channel`), whose
verifier runs the hearer and then the decision. Their registry alone is
`Deployments.transcriptAndChannel`. Units supply more: the record of a unit holds the readers
that it supplies (`Demonstrandum.UnitSpec`), as the line's unit supplies the reader of the line,
whose wrapper and sender start the line from the deployment's purpose. The registry of an
assembly is the statement layer's readers first and then those of its units
(`Deployments.ofReaders`), so a reader that a unit supplies does not change what the statement
layer's read (`Deployments.reader?_ofReaders`). A reader says which kinds of oracle message it
serves (`DeploymentReader.serves`), and the registry reads a deployment into a verifier only
where its reader serves each kind that the deployment gives a provider (`Deployments.verifier`);
a reader that reads no provider serves no kind. -/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The profile of a line, chosen by the deployer: the format of its frames, the bytes of a
slot, and the slots of the seed of a block. -/
structure LineProfile where
  /-- The profile of the format in which a frame is written. -/
  format : Nat
  /-- The bytes of a slot of a seed. -/
  width : Nat
  /-- The slots of a seed: the most coins of one block. -/
  capacity : Nat
  deriving DecidableEq

/-- Where the coins of a block of the claim's hearer come from, and with it how a proof is
carried. -/
inductive BlockSource where
  /-- No coin: the proof is the transcript of the claim's stage, given whole. -/
  | transcript
  /-- The line: a proof is chunks, and the coins of a block are drawn from the slots of the
  answer of a hash at the line of what was heard, at a purpose and a profile. -/
  | line (purpose : List UInt8) (profile : LineProfile)
  /-- A channel: the verifier hears what the prover says as the prover says it, and draws its
  coins as it hears, uniform coins of every type from the model's world; no proof is given. -/
  | channel
  deriving DecidableEq

/-- The most coins of one block that a source of coins can give: none with the transcript, the
slots of a seed on the line, and no bound from a channel. -/
def BlockSource.capacity : BlockSource → Option Nat
  | .transcript => some 0
  | .line _ profile => some profile.capacity
  | .channel => none

/-- The provider chosen for a kind of oracle message: the provider's key and the operation of
the hash that its check asks. No type of an item is chosen: the type of an item at a label of
the kind is the label's own. -/
structure ProviderChoice where
  kind : Key
  provider : Key
  hash : Key
  deriving DecidableEq

/-- **A deployment as data**: the source of the coins of a block, and the provider of each
kind of oracle message that the stages declare. -/
structure Deployment where
  coins : BlockSource
  providers : List ProviderChoice := []
  deriving DecidableEq

namespace Deployment

/-- The deployment with no coin and no provider: the proof is the transcript, given whole. -/
def direct : Deployment := { coins := .transcript }

/-- The deployment over a channel with no provider: the verifier hears the prover as it
speaks. -/
def channel : Deployment := { coins := .channel }

/-- The vocabulary of code in hand. -/
def codeVocabulary : Resolved → Vocabulary
  | .mk code .. => code.vocabulary

/-- The verifier of the deployment with no coin: of a tag, the claim and the transcript as
the proof, the decision of the claim and the transcript. -/
def directVerifier (decision : Resolved) : Resolved :=
  let signature := decision.signature
  .mk {
    vocabulary := codeVocabulary decision
    families := []
    interfaces := []
    slots := [signature]
    packages := []
    signature := ⟨signature.naturals, .bytes :: signature.parameters, signature.result,
      signature.interface⟩
    body := .mk [.call signature.result 0 ((List.range signature.naturals).map .parameter)
      [1, 0]] 0 } 0 [] [] [(decision, [])] []

/-- The prover of the deployment with no coin: of a tag, the claim and the witness of the one
speaking role, the transcript that the speaking role's program gives at the addresses of the
roles in order. None where the program is not of one witness and a transcript. -/
def directProver (signature : DescriptionSignature) (speaker : Resolved) : Option Resolved :=
  match speaker.signature.parameters, speaker.signature.result with
  | [claim, witness], .tuple [transcript, output, results] =>
    some (.mk {
      vocabulary := codeVocabulary speaker
      families := []
      interfaces := []
      slots := [speaker.signature]
      packages := []
      signature := ⟨signature.naturals, [.bytes, claim, witness], transcript,
        speaker.signature.interface⟩
      body := .mk [
        .call (.tuple [transcript, output, results]) 0
          ((List.range signature.naturals).map .parameter ++
            (List.range signature.roles.length).map .literal) [1, 0],
        .compute transcript (.project 0 0)] 0 } 0 [] [] [(speaker, [])] [])
  | _, _ => none

/-- The statement of a stage given a context of one public output: the stage's claim is the pair
of the output and the statement; none where it is not. -/
def statementAfter (output claim : Ty) : Option Ty :=
  match claim with
  | .tuple [given, statement] => if given = output then some statement else none
  | _ => none

/-- The verifier of the deployment with no coin given the public output of a setup: of a tag, the
output, the statement and the transcript as the proof, the decision of the pair of the output
and the statement, which is the stage's claim, and the transcript. -/
def directVerifierAfter (output statement : Ty) (decision : Resolved) : Resolved :=
  let signature := decision.signature
  .mk {
    vocabulary := codeVocabulary decision
    families := []
    interfaces := []
    slots := [signature]
    packages := []
    signature := ⟨signature.naturals, .bytes :: output :: statement :: signature.parameters.drop 1,
      signature.result, signature.interface⟩
    body := .mk [.compute (.tuple [output, statement]) (.tuple [2, 1]),
      .call signature.result 0 ((List.range signature.naturals).map .parameter) [0, 1]] 0 }
    0 [] [] [(decision, [])] []

/-- The prover of the deployment with no coin given the public output of a setup: of a tag, the
output, the statement and the witness of the one speaking role, the transcript that the
speaking role's program gives at the pair of the output and the statement, which is the stage's
claim. None where the program is not of one witness and a transcript. -/
def directProverAfter (output statement : Ty) (signature : DescriptionSignature)
    (speaker : Resolved) : Option Resolved :=
  match speaker.signature.parameters, speaker.signature.result with
  | [claim, witness], .tuple [transcript, given, results] =>
    some (.mk {
      vocabulary := codeVocabulary speaker
      families := []
      interfaces := []
      slots := [speaker.signature]
      packages := []
      signature := ⟨signature.naturals, [.bytes, output, statement, witness], transcript,
        speaker.signature.interface⟩
      body := .mk [
        .compute claim (.tuple [2, 1]),
        .call (.tuple [transcript, given, results]) 0
          ((List.range signature.naturals).map .parameter ++
            (List.range signature.roles.length).map .literal) [0, 1],
        .compute transcript (.project 0 0)] 0 } 0 [] [] [(speaker, [])] [])
  | _, _ => none

/-- The verifier over a channel: of a tag and the claim, the hearer of the claim, and then the
decision of the claim and the transcript that the hearer gives. Its operations are the
hearer's and the decision's. -/
def channelVerifier (hearer decision : Resolved) : Resolved :=
  let heard := hearer.signature
  let decided := decision.signature
  .mk {
    vocabulary := codeVocabulary decision
    families := []
    interfaces := []
    slots := [heard, decided]
    packages := []
    signature := ⟨decided.naturals, .bytes :: heard.parameters, decided.result,
      ⟨(heard.interface.keys ++ decided.interface.keys).eraseDups,
        (heard.interface.parameters ++ decided.interface.parameters).eraseDups⟩⟩
    body := .mk [
      .call heard.result 0 ((List.range heard.naturals).map .parameter) [0],
      .call decided.result 1 ((List.range decided.naturals).map .parameter) [1, 0]] 0 }
    0 [] [] [(hearer, []), (decision, [])] []

end Deployment

/-- **The programs of a stage that a verifier is made of**: the number of their naturals, the types
of the claim, of the transcript and of the output over these, the program that hears and draws, and
the decision. -/
structure Programs where
  naturals : Nat
  claim : Ty
  transcript : Ty
  output : Ty
  hearer : Resolved
  decision : Resolved

/-- The hearer and the decision of a stage as such programs, at the naturals and the types of the
stage's signature. -/
def Programs.ofStage (signature : DescriptionSignature) (hearer decision : Resolved) :
    Programs where
  naturals := signature.naturals
  claim := signature.claim
  transcript := signature.transcript
  output := signature.output
  hearer := hearer
  decision := decision

/-- **A reader of deployments**: which deployments it reads, and of one that it reads, what it
reads it into. -/
structure DeploymentReader where
  /-- Whether the reader reads a deployment. -/
  reads : Deployment → Bool
  /-- The verifier: the wrapper over the hearer and the decision of the claim's stage, at the
  vocabulary of the scheme, the types of the setup's public output (none without a setup) and the
  stage's signature; none where the reader refuses them. The verifier takes a tag as bytes, the
  context, the claim and a proof, in that order; over a channel, no proof. -/
  verifier : Vocabulary → Deployment → (context : List Ty) → DescriptionSignature →
    (hearer decision : Resolved) → Option Resolved
  /-- The prover: the speaking group's program under the sender, at the vocabulary of the scheme,
  the types of the setup's public output and the stage's signature, given also the decision of the
  claim's stage, which a sender may run (a provider's sender runs it to learn what it asks); none
  where the reader has no sender for it. The prover takes a tag as bytes, the context, the claim
  and a witness, and gives a proof. -/
  prover : Vocabulary → Deployment → (context : List Ty) → DescriptionSignature →
    (decision speaker : Resolved) → Option Resolved
  /-- Whether the reader's decoder draws a coin of a type from what the deployment has, given
  the number of values of each primitive type that the interpretation ranks. -/
  decodes : Deployment → (Key → Option Nat) → GroundTy → Bool
  /-- Whether the reader serves a kind of oracle message, as a vocabulary declares it, that a
  deployment that it reads gives a provider: every label of the kind that the vocabulary admits
  is one that the provider serves. A reader that reads no provider serves no kind. -/
  serves : Deployment → KindDecl → Bool := fun _ _ => false

namespace DeploymentReader

/-- **The reader of the transcript**: it reads the deployment with no coin and no provider. Its
verifier runs the decision on the transcript, and does not run the hearer, which it admits only
where the hearer draws no coin (every value of the transcript is then said by the prover, so a
transcript is what a hearer could hear). Its prover is the speaking role's program, whose sends
the model's world records. After a setup, the verifier and the prover take the setup's public
output before the statement and give the stage the pair of the two as its claim, so the
stage's code reads the output. It decodes no coin. -/
def transcript : DeploymentReader where
  reads := (· == Deployment.direct)
  verifier := fun _ _ context signature hearer decision =>
    if hearer.signature.interface.keys.contains Core.coin.key then none
    else match context with
      | [] => some (Deployment.directVerifier decision)
      | [output] => (Deployment.statementAfter output signature.claim).map fun statement =>
        Deployment.directVerifierAfter output statement decision
      | _ => none
  prover := fun _ _ context signature _ speaker =>
    match context with
    | [] => Deployment.directProver signature speaker
    | [output] => (Deployment.statementAfter output signature.claim).bind fun statement =>
      Deployment.directProverAfter output statement signature speaker
    | _ => none
  decodes := fun _ _ _ => false

/-- **The reader of the channel**: it reads the deployment over a channel with no provider. Its
verifier takes no proof: of a tag and the claim, it runs the hearer of the claim's stage, which
hears, draws and gives the transcript, and then the decision of the claim and that transcript,
which runs the told checks. Its prover is the speaking group's program, as the transcript's
reader's. It decodes every coin type, since the channel gives uniform coins of every type. A
scheme with a setup has no verifier over a channel here. -/
def channel : DeploymentReader where
  reads := (· == Deployment.channel)
  verifier := fun _ _ context _ hearer decision =>
    if context.isEmpty then some (Deployment.channelVerifier hearer decision) else none
  prover := fun _ _ context signature _ speaker =>
    if context.isEmpty then Deployment.directProver signature speaker else none
  decodes := fun _ _ _ => true

/-- The reader of the transcript reads the deployment with no coin and no provider, and no
other. -/
theorem transcript_reads (deployment : Deployment) :
    transcript.reads deployment = true ↔ deployment = Deployment.direct := by
  simp [transcript]

/-- The reader of the channel reads the deployment over a channel with no provider, and no
other. -/
theorem channel_reads (deployment : Deployment) :
    channel.reads deployment = true ↔ deployment = Deployment.channel := by
  simp [channel]

end DeploymentReader

/-- **A registry of deployments**: readers, of which the first that reads a deployment reads
it. -/
structure Deployments where
  readers : List DeploymentReader
  /-- The number of values of each primitive type that the interpretation ranks. -/
  sizes : Key → Option Nat := fun _ => none

namespace Deployments

/-- The registry of the statement layer's readers, the transcript's and the channel's, and then
the readers given. -/
def ofReaders (readers : List DeploymentReader) (sizes : Key → Option Nat := fun _ => none) :
    Deployments :=
  ⟨DeploymentReader.transcript :: DeploymentReader.channel :: readers, sizes⟩

/-- The registry of the statement layer: it reads the transcript and the channel. -/
def transcriptAndChannel : Deployments := ofReaders []

variable (registry : Deployments) (deployment : Deployment)

/-- The reader of a deployment: the first that reads it. -/
def reader? : Option DeploymentReader :=
  registry.readers.find? (·.reads deployment)

/-- Whether the registry's reader of a deployment serves each kind that the deployment gives a
provider, as a vocabulary declares it; a kind that the vocabulary does not declare is not
served. -/
def serves (vocabulary : Vocabulary) : Bool :=
  (registry.reader? deployment).any fun reader =>
    deployment.providers.all fun choice =>
      (vocabulary.kind? choice.kind).any (reader.serves deployment)

/-- The verifier that the registry reads a deployment into, at a vocabulary: none where its reader
does not serve a kind that the deployment gives a provider, as the vocabulary declares it. -/
def verifier (vocabulary : Vocabulary) (context : List Ty) (signature : DescriptionSignature)
    (hearer decision : Resolved) : Option Resolved :=
  (registry.reader? deployment).bind fun reader =>
    if deployment.providers.all fun choice =>
        (vocabulary.kind? choice.kind).any (reader.serves deployment)
    then reader.verifier vocabulary deployment context signature hearer decision
    else none

/-- The prover that the registry reads a deployment into, at a vocabulary. -/
def prover (vocabulary : Vocabulary) (context : List Ty) (signature : DescriptionSignature)
    (decision speaker : Resolved) : Option Resolved :=
  (registry.reader? deployment).bind fun reader =>
    reader.prover vocabulary deployment context signature decision speaker

/-- Whether the registry's reader of a deployment decodes a coin of a type. -/
def decodes (type : GroundTy) : Bool :=
  (registry.reader? deployment).any fun reader =>
    reader.decodes deployment registry.sizes type

/-- A registry of the statement layer's readers and others reads a deployment that neither of
the statement layer's readers reads with the first of the others that reads it. -/
theorem reader?_ofReaders (readers : List DeploymentReader)
    (notTranscript : deployment ≠ Deployment.direct)
    (notChannel : deployment ≠ Deployment.channel) :
    (ofReaders readers).reader? deployment = readers.find? (·.reads deployment) := by
  have transcript : DeploymentReader.transcript.reads deployment = false :=
    Bool.eq_false_iff.mpr fun reads =>
      notTranscript ((DeploymentReader.transcript_reads deployment).mp reads)
  have channel : DeploymentReader.channel.reads deployment = false :=
    Bool.eq_false_iff.mpr fun reads =>
      notChannel ((DeploymentReader.channel_reads deployment).mp reads)
  simp [reader?, ofReaders, transcript, channel]

end Deployments

end

end Demonstrandum
