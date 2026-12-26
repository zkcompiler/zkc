module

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

Its verifier is the verifier in hand at these uses (`committedVerifier`), and its prover the
sender in hand (`committedProver`), both from the root of the deployment's purpose. The header of a
wrapper is chosen from the scheme's vocabulary by the deployment (`wrapperVocabulary`): what the
line declares at its sizes, what the code of each commitment declares, the kinds and, for the
sender, the operations that it leaves to its caller. So a protocol declares nothing for its
deployment, and what the vocabulary declares for the prover alone, as for its private code, is in no
header of the verifier. Each use takes the unit as its setup: a deployment names no part of the
claim, so a use whose setup is another type is refused (`plainSetups`), and so is a stage with a
context. Its decoder is that of the reader of the line.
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

/-- The uses of a deployment at a vocabulary and a profile: for each kind that has a provider, in
the order of the vocabulary, the code of its commitment, checked against the kind. None where the
vocabulary does not declare the kind of a provider; a kind without a provider has no use. -/
def usesOf (served : List ServedUnit) (vocabulary : Vocabulary) (profile : Nat)
    (providers : List ProviderChoice) : Option (List Use) :=
  if providers.all fun choice => (vocabulary.kind? choice.kind).isSome then
    let provided := { vocabulary with
      kinds := vocabulary.kinds.filter fun kind => providers.any (·.kind = kind.key) }
    (choicesOf served providers).bind (uses? (served.map (·.unit)) provided profile)
  else none

/-- The reader of the setups at uses that each take the unit, in hand; none where a use takes
another setup. -/
def plainSetups (vocabulary : Vocabulary) (naturals : Nat) (claim : Ty) (uses : List Use) :
    Option Resolved :=
  (setupsDef? vocabulary naturals claim uses (uses.map fun _ => none)).map
    (.mk · 0 [] [] [] [])

/-- **The header of a wrapper**: the declarations of a vocabulary that the line has at its sizes,
those that the code of the commitment of each use has, the kinds of the uses, the operations that
the wrapper leaves to its caller, and what these mention in turn. -/
def wrapperVocabulary (whole : Vocabulary) (width capacity : Nat) (uses : List Use)
    (left : List OperationKey) : Vocabulary :=
  whole.mentioned <| left.map OperationKey.mention ++
    (vocabulary width capacity).declared.map (·.1) ++
    uses.flatMap fun use => .kind use.kind.key :: use.code.vocabulary.declared.map (·.1)

/-- The verifier in hand at uses, around the hearer and the decision of a stage, with a header out
of a vocabulary. -/
def committedVerifier (whole : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (profile width capacity : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) : Option Resolved :=
  let vocabulary := wrapperVocabulary whole width capacity uses []
  (plainSetups vocabulary signature.naturals signature.claim uses).map fun reader =>
    verifierInHand vocabulary uses (lineRoot purpose) profile width capacity hearer decision reader
      signature.naturals [signature.claim, signature.transcript, signature.output]

/-- The sender in hand at uses, around the speaking group's program and the decision of a stage,
with a header out of a vocabulary; none where the program does not take a claim and one witness, or
does not give a transcript, an output and results. -/
def committedProver (whole : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (profile width capacity : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) : Option Resolved :=
  let own := speaker.signature.interface.keys.filter (!Core.isInteraction ·)
  let vocabulary := wrapperVocabulary whole width capacity uses own
  match speaker.signature.parameters, speaker.signature.result with
  | [_, witness], .tuple [_, _, results] =>
    (plainSetups vocabulary signature.naturals signature.claim uses).map fun reader =>
      senderInHand vocabulary uses own (lineRoot purpose)
        profile width capacity speaker decision reader signature.naturals
        (List.range signature.roles.length)
        [signature.claim, witness, signature.transcript, signature.output, results]
  | _, _ => none

/-- The deployment over the line at a purpose and a profile, with the providers of the kinds. -/
def commitmentDeployment (purpose : List UInt8) (profile width capacity : Nat)
    (providers : List ProviderChoice) : Deployment :=
  { coins := .line purpose ⟨profile, width, capacity⟩, providers }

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
          committedVerifier vocabulary uses purpose profile width capacity signature hearer decision
      else none
    | _ => none
  prover := fun vocabulary deployment context signature decision speaker =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, providers⟩ =>
      if context.isEmpty then
        (usesOf served vocabulary profile providers).bind fun uses =>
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
