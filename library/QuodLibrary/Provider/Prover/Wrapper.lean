module

public import QuodLibrary.Provider.Prover.Datum
public import QuodLibrary.Provider.Wrapper

/-!
# The prover in hand of a provider, over a commitment's programs

What a statement over a provider reads of the prover's code beyond its meanings: the prover in
hand of a deployment over the line with a provider chosen for a kind, at any commitment's
programs (`ProverPrograms`).

**The prover in hand** (`proverInHand`). The line's sender around the prover of the provider
(`proverSpeaking`), over the hearing under the receipt and the decision under the answers that
the verifier in hand has (`providerInHand`, the same terms), so that the line starts from the
verifier's root. The commitment's package has `keep` and `root` in its slots, and the prover has
the speaking group's program, the stage's decision and `openAsked` in its own.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum QuodLibrary.Transport

@[expose] public section

variable (code : ProverPrograms)

/-- The commitment's package in hand, its slots filled by `keep` and `root`. -/
def commitOf (types : List TypeDecl) (handles : Nat) (kind : KindDecl) : ResolvedPackage :=
  .mk (commitPackage code types handles kind) 0 [] [] [(code.keep, []), (code.root, [])] []

/-- The record's package in hand. -/
def recordOf (types : List TypeDecl) (handles openings : Nat) (kind : KindDecl) (item : Ty)
    (length : Nat) : ResolvedPackage :=
  .mk (recordPackage code types handles openings kind item length) 0 [] [] [] []

/-- **The prover in hand at a kind of fixed vectors**: the line's sender around the prover of
the provider, over the hearing under the receipt and the decision under the answers that the
verifier in hand has. None where the speaking group's program does not take a claim and a
witness. -/
def proverInHand (purpose : List UInt8) (profile lineWidth lineCapacity handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision speaker : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) : Option Resolved :=
  let vocabulary := Deployment.codeVocabulary decision
  let state := stateOf code.toCommitmentCode handles openings
  let hearing := hearingUnder code.toCommitmentCode vocabulary signature hearer
    (receiptOf code.toCommitmentCode vocabulary handles openings kind) handles openings
  let deciding := decidingUnder code.toCommitmentCode vocabulary signature decision
    (answersOf code.toCommitmentCode vocabulary handles openings kind item length) handles
    openings
  let commit := commitOf code vocabulary.types handles kind
  let record := recordOf code vocabulary.types handles openings kind item length
  match speaker.signature.parameters with
  | [_, witness] =>
    lineProver purpose profile lineWidth lineCapacity
      { signature with
        transcript := heardType signature.transcript state
        output := decidedType signature.output state }
      hearing deciding
      (.mk (proverSpeaking code vocabulary signature.naturals signature.roles.length
          signature.claim witness speaker.signature decision.signature commit.signature
          record.signature handles openings kind) 0 [] []
        [(speaker, []), (decision, []), (code.openAsked, [])] [(commit, []), (record, [])])
  | _ => none

end

end QuodLibrary.Provider
