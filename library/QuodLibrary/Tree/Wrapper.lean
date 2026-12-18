module

public import QuodLibrary.Tree.Datum
public import QuodLibrary.Tree.Prover.Datum
public import QuodLibrary.Provider.Wrapper

/-!
# The reader of deployments of the tree provider

This module holds what a statement over the tree provider reads of the tree's unit beyond its
meanings: the reader of deployments over the line with the tree provider chosen for a kind. It
imports the provider's wrapper over a commitment's code and the line's reader, and nothing of
the laws, the theory or the bridges.

**The reader** (`providerReader`), at the sizes of the line and the width of a digest, the most
handles and the openings of each. It reads a deployment over the line at those sizes with the
tree provider chosen for one kind. Its verifier is the provider's verifier in hand
(`QuodLibrary.Provider.providerInHand`) at the tree's code (`treeCode`), where the stage's
vocabulary declares the kind and the kind is of fixed vectors, at a stage with no context; it
serves the kinds of fixed vectors; and its decoder is the line's. Its prover is the prover in
hand (`proverInHand`): the line's sender, from the verifier's root, around the prover of the
provider (`QuodLibrary.Tree.Prover.Datum`), which runs the speaking group's program under a
commitment of each vector by its tree, the decision under a record of what it asks, and then
says the openings that the verifier hears.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum QuodLibrary.Transport QuodLibrary.Provider

@[expose] public section

/-- The deployment over the line at a purpose and a profile with the tree provider chosen for a
kind. -/
def providerDeployment (purpose : List UInt8) (profile lineWidth lineCapacity : Nat)
    (kind : Key) : Deployment :=
  { coins := .line purpose ⟨profile, lineWidth, lineCapacity⟩,
    providers := [⟨kind, providerKey, hashKey⟩] }

/-- **The prover in hand at a kind of fixed vectors**: the line's sender around the prover of
the provider (`proverSpeaking`), over the hearing under the receipt and the decision under the
answers that the verifier in hand has, so that the line starts from the verifier's root. None
where the speaking group's program does not take a claim and a witness. -/
def proverInHand (purpose : List UInt8) (profile lineWidth lineCapacity width handles
      openings : Nat) (signature : DescriptionSignature) (hearer decision speaker : Resolved)
    (kind : KindDecl) (item : Ty) (length : Nat) : Option Resolved :=
  let vocabulary := Deployment.codeVocabulary decision
  let code := treeCode profile width item length
  let state := stateOf code handles openings
  let hearing := hearingUnder code vocabulary signature hearer
    (receiptOf code vocabulary handles openings kind) handles openings
  let deciding := decidingUnder code vocabulary signature decision
    (answersOf code vocabulary handles openings kind item length) handles openings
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
            providerInHand (treeCode profile width shape.1 shape.2) purpose profile lineWidth
              lineCapacity handles openings signature hearer decision kind shape.1 shape.2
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
  decodes := fun _ type => coinReduces lineWidth type
  serves := fun deployment kind =>
    providerReads lineWidth lineCapacity deployment && (vectorKind? kind).isSome

end

end QuodLibrary.Tree
