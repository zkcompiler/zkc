module

public import QuodLibrary.Provider.Prover.Share
public import QuodLibrary.Provider.Prover.Speaks
public import QuodLibrary.Provider.Prover.Wrapper

/-!
# The law of the provider's prover, for every commitment

The prover in hand of a provider (`proverInHand`) and its verifier in hand (`providerInHand`),
over one commitment's programs, obey the law of acceptance (`ProverAccepts`) at the commitment's
verifier's side and opener in the theory, where the commitment supplies its two shares
(`CommitmentShare`, `ProverShare`). The law is stated here once, for every commitment
(`providerProverLaw`); a commitment proves its shares and nothing of the wrapper, the record,
the line or the world.

SKELETON: the statement is real; whether its proof is open is said in `docs/holes.md`.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

public section

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]

set_option warn.sorry false in
/-- **The law of the prover's code at the prover and the verifier that the reader gives, for
every commitment.** At a view of an assembly whose first service is the line's hash at the
deployment's sizes, supplied by the line's unit, and whose second is the commitment's hash; at a
commitment's programs with its two shares at the kind's label; at a kind of fixed vectors of an
item and a length; where the reader gives a verifier of the stage's hearer and decision that is
checked and cannot stop, and a prover of them and a speaking group that takes the claim and a
witness, at naturals of the stage's count, its claim's type and the witness's type; where the
stage's interaction at names hears at most as many commitments as the commitment and the
receipt keep handles; where the formats at the profile accept nothing but what they write, and
read back a commitment and an opening of code that they write; and where the prover in hand is
checked code: the prover and the verifier in hand obey the law of acceptance, at the
commitment's verifier's side and opener in the theory, the payload and the chunk of the
prover's share, the root of the verifier's line, the kind's label and openings, and the stage's
roles.

HOLE(provider.prover): the proof, once for every commitment, from the two shares. The
prover's run: the line's sender around the speaking group's program under the commitment's
package says, at a function of the hash that agrees with the later cache, what the theory's
compiled prover says under the handler that commits (`keep` and `root` by their laws), draws
the coins of the line's slots at the cells of the chunks said, and gives the transcript at
which the hearing at payloads ends. The decision under the record reads each vector kept at the
handle's name as the theory reads its payload, and keeps the positions asked at each name in
order, within the bound where the transcript compiles. The opening phase says, of each handle
made, what `openAsked` gives, which reads as what the theory's opener says. The verifier's run
hears what the prover said, draws the same coins at the same cells, and accepts where the
compiled interaction accepts, by the equation of the law of the provider's code read at
functions of the two hashes. -/
theorem providerProverLaw
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) A D)
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (code : ProverPrograms) {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)
    (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision speaker : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (share : CommitmentShare a code.toCommitmentCode C ⟨kind.key, [], []⟩)
    (proverShare : ProverShare a code C opener ⟨kind.key, [], []⟩ profile length openings share)
    (verify prove : Resolved)
    (inHand : providerInHand code.toCommitmentCode purpose profile lineWidth lineCapacity handles
      openings signature hearer decision kind item length = some verify)
    (proved : proverInHand code purpose profile lineWidth lineCapacity handles openings signature
      hearer decision speaker kind item length = some prove)
    (checked : verify.checked v = true) (stops : verify.stopFree = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    {claimSlot witnessType : Ty}
    (spoken : speaker.signature.parameters = [claimSlot, witnessType]) (witness : GroundTy)
    (witnessed : witnessType.eval (naturals ++ List.range signature.roles.length) [] [] = witness)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile)
    (readsComs : ∀ com : El a.library.interpretation.carrier share.comG,
      readValue a.library.interpretation.formats profile share.comG
        (writeValue a.library.interpretation.formats profile share.comG com) = some (com, []))
    (readsOpenings : ∀ opening : El a.library.interpretation.carrier
        (.tuple (.nat :: share.itemG :: share.more)),
      readValue a.library.interpretation.formats profile _
        (writeValue a.library.interpretation.formats profile _ opening) = some (opening, []))
    (checkedProver : prove.checked v = true) :
    ProverAccepts a C opener ⟨kind.key, [], []⟩ proverShare.payloadOf proverShare.chunkOf
      (providerRoot code.toCommitmentCode purpose profile lineWidth lineCapacity handles openings
        signature hearer decision kind item length)
      profile (openingsAt ⟨kind.key, [], []⟩ openings) signature.roles.length hearer decision
      speaker verify prove naturals claim witness := sorry

end

end QuodLibrary.Provider
