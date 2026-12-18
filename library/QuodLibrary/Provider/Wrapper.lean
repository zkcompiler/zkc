module

public import QuodLibrary.Provider.Datum
public import QuodLibrary.Transport.Wrapper

/-!
# The verifier in hand of a provider, over a commitment's code

What a statement over a provider reads of the provider's code beyond its meanings: the verifier
in hand of a deployment over the line with a provider chosen for a kind, at any commitment's
code (`CommitmentCode`). It imports the line's reader, which it composes with, and nothing of
the laws, the theory or the bridges.

**The verifier in hand** (`providerInHand`). Of the hearer and the decision of a stage, at a kind
of fixed vectors (`vectorKind?`): the receipt and the answers of the provider
(`receiptPackage`, `answerPackage`) over the description's types and the commitment's functions
and operations; the hearing under the receipt and the decision under the answers
(`providerHearing`, `providerDecision`); the verifier that the line's reader reads a deployment
over the line with no provider into, around those two at the types of what they give; and the
wrapper of the provider around that verifier and the commitment's check (`providerVerifier`).
The root of the line is computed from the canonical bytes of what the line's wrapper links, so
it binds the stage's hearer and decision and the packages; the check of the openings, after the
line, is the commitment's fixed code. The verifier is checked code in the vocabulary of the
line's unit, the commitment's unit and the kind, so the store binds it; it makes handles,
through the receipt, and its operations hold no query of the kind, so it reads the world's table
rightly and the safety of a covered verifier and its totality are stated of it.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum QuodLibrary.Transport

@[expose] public section

variable (code : CommitmentCode)

/-- The state of the provider's packages at a commitment's code. -/
def stateOf (handles openings : Nat) : Ty :=
  providerState code.com code.opening handles openings

/-- The receipt of the provider at a kind of fixed vectors, over the description's types. -/
def receiptOf (vocabulary : Vocabulary) (handles openings : Nat) (kind : KindDecl) :
    ResolvedPackage :=
  .mk (receiptPackage vocabulary.types code.vocabulary.functions code.vocabulary.operations
    handles openings kind code.com code.opening) 0 [] [] [] []

/-- The answers of the provider at a kind of fixed vectors, over the description's types. -/
def answersOf (vocabulary : Vocabulary) (handles openings : Nat) (kind : KindDecl) (item : Ty)
    (length : Nat) : ResolvedPackage :=
  .mk (answerPackage vocabulary.types code.vocabulary.functions code.vocabulary.operations
    handles openings kind code.com code.opening code.same item length) 0 [] [] [] []

/-- The hearing under a receipt: the stage's hearer run under it, and the openings heard. -/
def hearingUnder (vocabulary : Vocabulary) (signature : DescriptionSignature) (hearer : Resolved)
    (receipt : ResolvedPackage) (handles openings : Nat) : Resolved :=
  .mk (providerHearing vocabulary signature.naturals signature.claim signature.transcript
    hearer.signature receipt.signature code.com code.opening handles openings) 0 [] []
    [(hearer, [])] [(receipt, [])]

/-- The decision under the answers: the stage's decision run under them. -/
def decidingUnder (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (decision : Resolved) (answers : ResolvedPackage) (handles openings : Nat) : Resolved :=
  .mk (providerDecision vocabulary signature.naturals signature.claim signature.transcript
    signature.output decision.signature answers.signature (stateOf code handles openings)) 0 []
    [] [(decision, [])] [(answers, [])]

/-- The verdict after the hearing under the provider: the decision under the answers, and then
the check of each opening of each handle made, as the verifier in hand has them after the
line. -/
def verdictUnder (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (deciding : Resolved) (handles openings : Nat) : Resolved :=
  .mk (providerVerdict vocabulary signature.naturals signature.claim signature.transcript
    signature.output deciding.signature code.check.signature code.com code.opening code.statics
    handles openings) 0 [] [] [(deciding, []), (code.check, [])] []

/-- **The verifier in hand at a kind of fixed vectors**: the wrapper of the provider around the
verifier that the line's reader gives of the hearing and the decision under the package, and
around the commitment's check. None where the line's reader gives none. -/
def providerInHand (purpose : List UInt8) (profile lineWidth lineCapacity handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl) (item : Ty)
    (length : Nat) : Option Resolved :=
  let vocabulary := Deployment.codeVocabulary decision
  let state := stateOf code handles openings
  let hearing := hearingUnder code vocabulary signature hearer
    (receiptOf code vocabulary handles openings kind) handles openings
  let deciding := decidingUnder code vocabulary signature decision
    (answersOf code vocabulary handles openings kind item length) handles openings
  ((lineReader lineWidth lineCapacity).verifier
      (lineDeployment purpose profile lineWidth lineCapacity) []
      { signature with
        transcript := heardType signature.transcript state
        output := decidedType signature.output state }
      hearing deciding).map fun line =>
    .mk (providerVerifier vocabulary signature.naturals signature.claim signature.output
      line.signature code.check.signature code.com code.opening code.statics handles openings) 0
      [] [] [(line, []), (code.check, [])] []

end

end QuodLibrary.Provider
