module

public import Quod.Datum.Deployment
public import QuodLibrary.Transport.Opening.Datum
public import QuodLibrary.Transport.Wrapper

/-!
# The reader of deployments over the line with a commitment for each kind

A deployment over the line gives each kind of oracle message a provider: the name of a unit of
commitments and the name of its hash. The reader (`commitmentReader`) is written at the sizes of
the line and at a list of units that it serves (`ServedUnit`), each with the name of its hash and
the unit's arguments. The uses of the deployment (`usesOf`) are the codes that the units give for
the kinds with a provider, as the scheme's vocabulary declares them, each checked against its kind
(`Quod.Datum.uses?`). That each kind of the protocol has a provider is asked of the scheme
(`Demonstrandum.CheckedScheme.kindsProvided`).

Its verifier is the verifier in hand at these uses (`committedVerifier`). Its prover is the sender
in hand (`committedProver`) at the same uses with what the units give a prover (`committingUsesOf`,
`Quod.Datum.committingUses?`). Both start from the root of the deployment's purpose. Each use takes
the unit as its setup: a deployment names no part of the claim, so a use whose setup is another type
is refused (`plainSetups`), and so is a stage with a context. Its decoder is that of the reader of
the line.

An author writes a deployment as other data, with the units, their settings and what answers their
operations (`Quod.Datum.DeploymentChoices`): `commitmentDeployment?` gives the deployment that it
asks for, where these units are served.

**The header.** Three items of a program stand under one header, which is chosen from the scheme's
vocabulary (`wrapperVocabulary`): the wrapper, the package of the commitments and the reader of the
setups. It has what the three mention (`verifierMentions`, `senderMentions`), as the types of the
claim, which the reader takes, and the operations that the sender leaves to its caller; what the
line declares at its sizes; and the kinds, with what the code of each commitment declares. So a
protocol declares nothing for its deployment, and what the vocabulary declares for the prover alone,
as for its private code, is in no header of the verifier. No program is refused for this choice: one
that is checked code with the whole vocabulary in the header is checked code with this one
(`QuodLibrary.Transport.Opening.Header`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum QuodLibrary.Commitment

@[expose] public section

/-- A unit of commitments that a reader serves: the unit, the name by which a deployment names its
hash, and the arguments that the unit is given. -/
structure ServedUnit where
  /-- The unit of commitments. -/
  unit : CommitmentUnit
  /-- The name of the unit's hash in a deployment. -/
  hash : Key
  /-- The arguments that the unit is given. -/
  arguments : List Nat

/-- The served unit that a deployment's choice names, by the unit and by its hash. -/
def servedBy (served : List ServedUnit) (choice : ProviderChoice) : Option ServedUnit :=
  served.find? fun entry => entry.unit.name == choice.provider && entry.hash == choice.hash

/-- The choices of a deployment with the arguments of the units that it names; none where a choice
names no served unit. -/
def choicesOf (served : List ServedUnit) (providers : List ProviderChoice) :
    Option (List Choice) :=
  providers.mapM fun choice => (servedBy served choice).map fun entry =>
    ⟨choice.kind, choice.provider, entry.arguments⟩

/-- A vocabulary with those of its kinds that have a provider. -/
def providedOf (vocabulary : Vocabulary) (providers : List ProviderChoice) : Vocabulary :=
  { vocabulary with
    kinds := vocabulary.kinds.filter fun kind => providers.any (·.kind = kind.key) }

/-- The uses of a deployment at a vocabulary and a profile: for each kind that has a provider, in
the order of the vocabulary, the code of its commitment, checked against the kind. None where the
vocabulary does not declare the kind of a provider; a kind without a provider has no use. -/
def usesOf (served : List ServedUnit) (vocabulary : Vocabulary) (profile : Nat)
    (providers : List ProviderChoice) : Option (List Use) :=
  if providers.all fun choice => (vocabulary.kind? choice.kind).isSome then
    (choicesOf served providers).bind
      (uses? (served.map (·.unit)) (providedOf vocabulary providers) profile)
  else none

/-- The uses of a deployment as a prover has them: those that a verifier has, each with what the
unit that its provider names gives a prover, checked against the kind and the code. -/
def committingUsesOf (served : List ServedUnit) (vocabulary : Vocabulary) (profile : Nat)
    (providers : List ProviderChoice) : Option (List CommittingUse) :=
  (usesOf served vocabulary profile providers).bind fun uses =>
    (choicesOf served providers).bind fun choices =>
      committingUses? (served.map (·.unit)) (providedOf vocabulary providers) profile choices uses

/-- The reader of the setups at uses that each take the unit, with no vocabulary in its header; none
where a use takes another setup. -/
def plainSetups (naturals : Nat) (claim : Ty) (uses : List Use) : Option Def :=
  setupsDef? .none naturals claim uses (uses.map fun _ => none)

/-! ## The header of a wrapper -/

/-- What the items under the header of the verifier in hand mention: the wrapper, the package that
checks the commitments and the reader of the setups. A vocabulary is no part of what an item
mentions, and each has none here. -/
def verifierMentions (uses : List Use) (root : ByteArray) (profile width capacity : Nat)
    (reader : Def) : List Mention :=
  let keeper := checkingPackage .none uses
  (verifierDef .none (uses.map (·.kind)) (setupsType uses) keeper.signature root profile width
    capacity).mentions ++ keeper.mentions ++ reader.mentions

/-- What the items under the header of the sender in hand mention: the wrapper, which leaves some
operations to its caller, the package that commits and the reader of the setups. -/
def senderMentions (uses : List CommittingUse) (left : List OperationKey) (root : ByteArray)
    (profile width capacity : Nat) (reader : Def) : List Mention :=
  let keeper := committingPackage .none uses
  (senderDef .none ((checkedUses uses).map (·.kind)) (setupsType (checkedUses uses)) left
    keeper.signature root profile width capacity).mentions ++ keeper.mentions ++ reader.mentions

/-- **The header of a wrapper**: the declarations of a vocabulary that the items under the header
mention, those that the line has at its sizes, the kinds of the uses, those that the code of the
commitment of each has, and what these mention in turn. -/
def wrapperVocabulary (whole : Vocabulary) (width capacity : Nat) (uses : List Use)
    (items : List Mention) : Vocabulary :=
  whole.mentioned <| items ++ (vocabulary width capacity).declared.map (·.1) ++
    uses.flatMap fun use => .kind use.kind.key :: use.code.vocabulary.declared.map (·.1)

/-! ## The programs of the reader -/

/-- The verifier in hand at uses, around the hearer and the decision of a stage, with a vocabulary
in the header of its wrapper and the code of the reader of the setups. -/
def committedVerifierIn (vocabulary : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (profile width capacity : Nat) (programs : Programs) (reader : Def) : Resolved :=
  verifierInHand vocabulary uses (lineRoot purpose) profile width capacity programs.hearer
    programs.decision (.mk { reader with vocabulary } 0 [] [] [] []) programs.naturals
    [programs.claim, programs.transcript, programs.output]

/-- The verifier in hand at uses, around the hearer and the decision of a stage, with the header
that is chosen out of a vocabulary. -/
def committedVerifier (whole : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (profile width capacity : Nat) (programs : Programs) : Option Resolved :=
  (plainSetups programs.naturals programs.claim uses).map fun reader =>
    committedVerifierIn (wrapperVocabulary whole width capacity uses
        (verifierMentions uses (lineRoot purpose) profile width capacity reader))
      uses purpose profile width capacity programs reader

/-- The operations of a speaking group's program that are no interaction: the sender leaves them to
its caller. -/
def leftOf (speaker : Resolved) : List OperationKey :=
  speaker.signature.interface.keys.filter (!Core.isInteraction ·)

/-- The sender in hand at uses, around the speaking group's program and the decision of a stage,
with a vocabulary in the header of its wrapper and the code of the reader of the setups; none where
the program does not take a claim and one witness, or does not give a transcript, an output and
results. -/
def committedProverIn (vocabulary : Vocabulary) (uses : List CommittingUse) (purpose : List UInt8)
    (profile width capacity : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) (reader : Def) : Option Resolved :=
  match speaker.signature.parameters, speaker.signature.result with
  | [_, witness], .tuple [_, _, results] =>
    some (senderInHand vocabulary uses (leftOf speaker) (lineRoot purpose) profile width capacity
      speaker decision (.mk { reader with vocabulary } 0 [] [] [] []) signature.naturals
      (List.range signature.roles.length)
      [signature.claim, witness, signature.transcript, signature.output, results])
  | _, _ => none

/-- The sender in hand at uses, around the speaking group's program and the decision of a stage,
with the header that is chosen out of a vocabulary. -/
def committedProver (whole : Vocabulary) (uses : List CommittingUse) (purpose : List UInt8)
    (profile width capacity : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) : Option Resolved :=
  (plainSetups signature.naturals signature.claim (checkedUses uses)).bind fun reader =>
    committedProverIn (wrapperVocabulary whole width capacity (checkedUses uses)
        (senderMentions uses (leftOf speaker) (lineRoot purpose) profile width capacity reader))
      uses purpose profile width capacity signature decision speaker reader

/-- The deployment over the line at a purpose and a profile, with the providers of the kinds. -/
def commitmentDeployment (purpose : List UInt8) (profile width capacity : Nat)
    (providers : List ProviderChoice) : Deployment :=
  { coins := .line purpose ⟨profile, width, capacity⟩, providers }

/-- **The provider that a use of a commitment asks for**: under the key of the kind the unit, and of
the names of hashes that are served the first under which the reader finds the unit (`servedBy`) at
the arguments of the use. None where the reader finds the unit under no name at these arguments. The
version of the unit is not compared, since a provider says none. -/
def providerOf? (served : List ServedUnit) (use : UnitUse) : Option ProviderChoice :=
  (served.map fun entry => ⟨use.key, use.unit.key, entry.hash⟩).find? fun choice =>
    (servedBy served choice).any (·.arguments == use.arguments)

/-- **The deployment over the line with commitments that choices ask for**, at a capacity of a block
and at the units that are served: the line at their purpose and in their format, with slots of the
one number that their transport takes, and the provider of each kind that they commit to. None for
another carrier, none where they commit to nothing, and none where the reader does not find a
commitment at the arguments of its use (`providerOf?`).

What a deployment has no place for is not compared: which unit the transport is, the versions of the
units, the functions that answer their operations, and the uses of other units. -/
def commitmentDeployment? (served : List ServedUnit) (choices : DeploymentChoices)
    (capacity : Nat) : Option Deployment :=
  match choices.carrier, choices.commitments with
  | .line purpose ⟨_, _, [width], _⟩, use :: rest =>
    (((use :: rest).map (·.use)).mapM (providerOf? served)).map
      (commitmentDeployment purpose choices.format width capacity)
  | _, _ => none

/-- Whether a deployment is over the line at the sizes with a provider for some kind, and each
provider that it names is served. -/
def commitmentReads (width capacity : Nat) (served : List ServedUnit) : Deployment → Bool
  | ⟨.line _ ⟨_, width', capacity'⟩, choice :: rest⟩ =>
    width' == width && capacity' == capacity &&
      (choice :: rest).all fun choice => (servedBy served choice).isSome
  | _ => false

/-- **The reader of the line with commitments** at the sizes of the line and the units served. Its
verifier and its prover are the wrappers in hand at the uses of the deployment, where the stage has
no context. It serves a kind where the unit that the deployment names gives code that serves the
kind, and it decodes as the reader of the line does. -/
def commitmentReader (width capacity : Nat) (served : List ServedUnit) : DeploymentReader where
  reads := commitmentReads width capacity served
  verifier := fun vocabulary deployment context signature hearer decision =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, providers⟩ =>
      if context.isEmpty then
        (usesOf served vocabulary profile providers).bind fun uses =>
          committedVerifier vocabulary uses purpose profile width capacity
            (.ofStage signature hearer decision)
      else none
    | _ => none
  prover := fun vocabulary deployment context signature decision speaker =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, providers⟩ =>
      if context.isEmpty then
        (committingUsesOf served vocabulary profile providers).bind fun uses =>
          committedProver vocabulary uses purpose profile width capacity signature decision speaker
      else none
    | _ => none
  decodes := fun _ sizes type => coinReduces sizes width type
  serves := fun deployment kind =>
    match deployment with
    | ⟨.line _ ⟨profile, _, _⟩, providers⟩ =>
      providers.any fun choice => choice.kind == kind.key &&
        ((servedBy served choice).bind fun entry =>
          entry.unit.code? kind.key profile entry.arguments [] [] kind).isSome
    | _ => false

end

end QuodLibrary.Transport
