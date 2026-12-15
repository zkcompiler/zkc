module

public import QuodLibrary.Tree.Datum
public import QuodLibrary.Tree.Prover.Datum
public import QuodLibrary.Transport.Wrapper

/-!
# The reader of deployments of the tree provider

This module holds what a statement over the tree provider reads of the tree's unit beyond its
meanings: the verifier in hand of a deployment over the line with the tree provider chosen for a
kind, and the reader of such deployments. It imports the line's reader, which it composes with,
and nothing of the laws, the theory or the bridges.

**The verifier in hand** (`providerInHand`). Of the hearer and the decision of a stage, at a kind
of fixed vectors (`vectorKind?`): the receipt and the answers of the provider
(`receiptPackage`, `answerPackage`) over the description's types; the hearing under the receipt
and the decision under the answers (`providerHearing`, `providerDecision`); the verifier that
the line's reader reads a deployment over the line with no provider into, around those two at
the types of what they give; and the wrapper of the provider around that verifier and the check
of a path (`providerVerifier`). The root of the line is computed from the canonical bytes of what
the line's wrapper links, so it binds the stage's hearer and decision and the packages; the
check of the openings, after the line, is the tree's fixed code at the deployment's profile and
the unit's width. The verifier is checked code in the vocabulary of the line's unit, the tree's
unit and the kind, so the store binds it; it makes handles, through the receipt, and its
operations hold no query of the kind, so it reads the world's table rightly and the safety of
a covered verifier and its totality are stated of it.

**The reader** (`providerReader`), at the sizes of the line and the width of a digest, the most
handles and the openings of each. It reads a deployment over the line at those sizes with the
tree provider chosen for one kind. Its verifier is the verifier in hand where the stage's
vocabulary declares the kind and the kind is of fixed vectors, at a stage with no context; it
serves the kinds of fixed vectors; and its decoder is the line's. Its prover is the prover in
hand (`proverInHand`): the line's sender, from the verifier's root, around the prover of the
provider (`QuodLibrary.Tree.Prover.Datum`), which runs the speaking group's program under a
commitment of each vector by its tree, the decision under a record of what it asks, and then
says the openings that the verifier hears.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum QuodLibrary.Transport

@[expose] public section

/-- The deployment over the line at a purpose and a profile with the tree provider chosen for a
kind. -/
def providerDeployment (purpose : List UInt8) (profile lineWidth lineCapacity : Nat)
    (kind : Key) : Deployment :=
  { coins := .line purpose ⟨profile, lineWidth, lineCapacity⟩,
    providers := [⟨kind, providerKey, hashKey⟩] }

/-- The receipt of the provider at a kind of fixed vectors, over the description's types. -/
def receiptOf (vocabulary : Vocabulary) (width handles openings : Nat) (kind : KindDecl)
    (item : Ty) (length : Nat) : ResolvedPackage :=
  .mk (receiptPackage vocabulary.types width handles openings kind item (depthOf length)) 0 []
    [] [] []

/-- The answers of the provider at a kind of fixed vectors, over the description's types. -/
def answersOf (vocabulary : Vocabulary) (width handles openings : Nat) (kind : KindDecl)
    (item : Ty) (length : Nat) : ResolvedPackage :=
  .mk (answerPackage vocabulary.types width handles openings kind item length (depthOf length))
    0 [] [] [] []

/-- The hearing under a receipt: the stage's hearer run under it, and the openings heard. -/
def hearingUnder (vocabulary : Vocabulary) (signature : DescriptionSignature) (hearer : Resolved)
    (receipt : ResolvedPackage) (width : Nat) (item : Ty) (length handles openings : Nat) :
    Resolved :=
  .mk (providerHearing vocabulary signature.naturals signature.claim signature.transcript
    hearer.signature receipt.signature width item (depthOf length) handles openings) 0 [] []
    [(hearer, [])] [(receipt, [])]

/-- The decision under the answers: the stage's decision run under them. -/
def decidingUnder (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (decision : Resolved) (answers : ResolvedPackage) (width : Nat) (item : Ty)
    (length handles openings : Nat) : Resolved :=
  .mk (providerDecision vocabulary signature.naturals signature.claim signature.transcript
    signature.output decision.signature answers.signature
    (providerState width item (depthOf length) handles openings)) 0 [] []
    [(decision, [])] [(answers, [])]

/-- The verdict after the hearing under the provider: the decision under the answers, and then
the check of each opening of each handle made, as the verifier in hand has them after the
line. -/
def verdictUnder (profile : Nat) (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (deciding : Resolved) (width : Nat) (item : Ty) (length handles openings : Nat) : Resolved :=
  let check := pathCheckAt profile width item
  .mk (providerVerdict vocabulary signature.naturals signature.claim signature.transcript
    signature.output deciding.signature check.signature width item (depthOf length) handles
    openings) 0 [] [] [(deciding, []), (check, [])] []

/-- **The verifier in hand at a kind of fixed vectors**: the wrapper of the provider around the
verifier that the line's reader gives of the hearing and the decision under the package, and
around the check of a path. None where the line's reader gives none. -/
def providerInHand (purpose : List UInt8) (profile lineWidth lineCapacity width handles
      openings : Nat) (signature : DescriptionSignature) (hearer decision : Resolved)
    (kind : KindDecl) (item : Ty) (length : Nat) : Option Resolved :=
  let vocabulary := Deployment.codeVocabulary decision
  let state := providerState width item (depthOf length) handles openings
  let hearing := hearingUnder vocabulary signature hearer
    (receiptOf vocabulary width handles openings kind item length) width item length handles
    openings
  let deciding := decidingUnder vocabulary signature decision
    (answersOf vocabulary width handles openings kind item length) width item length handles
    openings
  let check := pathCheckAt profile width item
  ((lineReader lineWidth lineCapacity).verifier
      (lineDeployment purpose profile lineWidth lineCapacity) []
      { signature with
        transcript := heardType signature.transcript state
        output := decidedType signature.output state }
      hearing deciding).map fun line =>
    .mk (providerVerifier vocabulary signature.naturals signature.claim signature.output
      line.signature check.signature width item (depthOf length) handles openings) 0 [] []
      [(line, []), (check, [])] []

/-- **The prover in hand at a kind of fixed vectors**: the line's sender around the prover of
the provider (`proverSpeaking`), over the hearing under the receipt and the decision under the
answers that the verifier in hand has, so that the line starts from the verifier's root. None
where the speaking group's program does not take a claim and a witness. -/
def proverInHand (purpose : List UInt8) (profile lineWidth lineCapacity width handles
      openings : Nat) (signature : DescriptionSignature) (hearer decision speaker : Resolved)
    (kind : KindDecl) (item : Ty) (length : Nat) : Option Resolved :=
  let vocabulary := Deployment.codeVocabulary decision
  let state := providerState width item (depthOf length) handles openings
  let hearing := hearingUnder vocabulary signature hearer
    (receiptOf vocabulary width handles openings kind item length) width item length handles
    openings
  let deciding := decidingUnder vocabulary signature decision
    (answersOf vocabulary width handles openings kind item length) width item length handles
    openings
  let commit : ResolvedPackage :=
    .mk (commitPackage vocabulary.types profile width handles kind item length) 0 [] [] [] []
  let record : ResolvedPackage :=
    .mk (recordPackage vocabulary.types width handles openings kind item length) 0 [] [] [] []
  match speaker.signature.parameters with
  | [_, witness] =>
    lineProver purpose profile lineWidth lineCapacity
      { signature with
        transcript := heardType signature.transcript state
        output := decidedType signature.output state }
      hearing deciding
      (.mk (proverSpeaking vocabulary signature.naturals signature.roles.length signature.claim
          witness speaker.signature decision.signature commit.signature record.signature width
          handles openings kind item length) 0 [] [] [(speaker, []), (decision, [])]
        [(commit, []), (record, [])])
  | _ => none

/-- Whether a deployment is over the line at the sizes with the tree provider chosen for one
kind. -/
def providerReads (lineWidth lineCapacity : Nat) : Deployment → Bool
  | ⟨.line _ ⟨_, width, capacity⟩, [choice]⟩ =>
    width == lineWidth && capacity == lineCapacity && choice.provider == providerKey &&
      choice.hash == hashKey
  | _ => false

/-- **The reader of the tree provider** at the sizes of the line, the width of a digest, the
most handles and the openings of each: it reads a deployment over the line with the tree
provider chosen for one kind into the verifier in hand, at a kind of fixed vectors that the
stage's vocabulary declares and a stage with no context, and the prover likewise into the
prover in hand. It serves the kinds of fixed vectors and decodes as the line's reader does. -/
def providerReader (lineWidth lineCapacity width handles openings : Nat) : DeploymentReader where
  reads := providerReads lineWidth lineCapacity
  verifier := fun deployment context signature hearer decision =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, [choice]⟩ =>
      if context.isEmpty then
        ((Deployment.codeVocabulary decision).kind? choice.kind).bind fun kind =>
          (vectorKind? kind).bind fun shape =>
            providerInHand purpose profile lineWidth lineCapacity width handles openings
              signature hearer decision kind shape.1 shape.2
      else none
    | _ => none
  prover := fun deployment context signature hearer decision speaker =>
    match deployment with
    | ⟨.line purpose ⟨profile, _, _⟩, [choice]⟩ =>
      if context.isEmpty then
        ((Deployment.codeVocabulary decision).kind? choice.kind).bind fun kind =>
          (vectorKind? kind).bind fun shape =>
            proverInHand purpose profile lineWidth lineCapacity width handles openings
              signature hearer decision speaker kind shape.1 shape.2
      else none
    | _ => none
  decodes := fun _ type => lineSupports lineWidth type
  serves := fun deployment kind =>
    providerReads lineWidth lineCapacity deployment && (vectorKind? kind).isSome

end

end QuodLibrary.Tree
