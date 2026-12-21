module

public import QuodLibrary.Tree.Compiled
public import QuodLibrary.Tree.Prover.Share
public import QuodLibrary.Provider.Prover.Speaks
import QuodLibrary.Provider.Prover.Law
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Natural.Laws

/-!
# The law of acceptance of the prover's code at the tree provider

The prover that the tree's reader gives runs the speaking group's program under a commitment
that hashes each vector said and says its root through the line, then the stage's decision on the
transcript that the program gives under a record of the positions asked, then the openings of
each handle made: the provider's prover (`QuodLibrary.Provider.proverSpeaking`) at the tree's
programs (`treeProverPrograms`). The law that ties it to the prover of the interaction compiled
by a provider over a hash is stated once, for every commitment
(`QuodLibrary.Provider.ProverAccepts`): every outcome of the honest run of the prover and the
verifier in hand accepts, where the line's slots draw every coin of the path that the compiled
prover says and the compiled interaction accepts its end. This module is the tree's instance of
it (`treeProverLaw`): the law of the provider's prover, stated once for every commitment
(`QuodLibrary.Provider.providerProverLaw`), at the tree's share of the verifier's side
(`treeShare`) and its share of the prover (`treeProverShare`).

**What the tree gives the law** is in `QuodLibrary.Tree.Prover.Kept`: the payload of a vector is
the leaves that the commitment hashes (`vectorLeaves`: the item's bytes at each position, the last
item past the length), the chunk of a commitment is the format of its digest (`digestChunk`), and
the verifier's side and the opener are the theory's, at chunks (`chunkChecking`, `chunkOpener`).

No reading of paths sees the transcript that a program gives, and the code runs the decision on
it: the tests show a program that says the same path as another and gives another handle, which
the code's verifier rejects. So the law takes a condition on what the program gives, and the
compiled prover opens the queries of the view returned, as the code does.

The attacks that the tests run on it, each evaluated at fixed functions on the code's side and
on the compiled side: a speaking group that makes its handle through a package of its own has no
proof, and its compiled prover says no commitment, so the compiled interaction does not end; a
hearer that makes its handle itself agrees with the compiled interaction, both accepting where
the decision asks nothing and both failing where it asks; a decision that makes a handle names
the handle committed below the count, both accepting, and none past it, both failing; a decision
that provides the kind's query itself is accepted on both sides; a speaking group that gives
another transcript than the hearing's is rejected by the code, and is outside the condition on
what the program gives; two commitments at a reader of one handle give no proof while the
compiled interaction accepts, which the condition on the commitments heard excludes. So the law
takes no condition on the origin of handles.

SKELETON: real. The law at the prover and the verifier that the reader gives is stated where
the two services are as in the law of the verifier's code, the tree's unit and the prover's
function are installed, the verifier is checked and cannot stop, the speaking group takes the
claim and one witness, the stage's interaction at names hears at most as many commitments as the
code keeps handles, the formats at the profile accept nothing but what they write, the format of
an item reads back what it writes, the chunk of an opening, as the prover's code writes it, reads
back what it writes, and the prover in hand is checked code. The condition on the chunk is one of
its own: in the chunk the item stands before the digests of the siblings, and a format of the
item that reads back only where nothing follows meets every other condition while the honest run
refuses (the tests carry it); a format of the item that reads back before any bytes gives it
(`opened_readsBack`). The check of the prover in hand is asked because the wrapper around a
checked speaking group is not always checked code: a speaking group may send a payload of another
kind, which the wrapper answers with no package; the generated prover of a goal of completeness
that a model covers is checked code (`Model.prover_checked_of_covered`). The law rests on two
holes: the law of the provider's prover (`provider.prover`), and the law of `keep` in the tree's
share of the prover (`tree.keep`).
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodLibrary.Provider

public section

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

/-! ## The chunk of an opening -/

/-- A digest is read back from its bytes, followed by any bytes, under every formats: it is a
sequence of bounded naturals, which no format of a primitive type reads. -/
theorem digest_readsBefore {carrier : Carriers} (formats : Formats carrier)
    (profile width : Nat) :
    ∀ (value : El carrier (digestType width)) (rest : List UInt8),
      readValue formats profile (digestType width)
        (writeValue formats profile (digestType width) value ++ rest) = some (value, rest) := by
  simp only [digestType, QuodLibrary.Tree.digest, Ty.eval]
  refine readValue_writeValue_sequence formats profile fun _ byte rest => ?_
  simp only [writeValue, readValue, Quod.Datum.Bytes.readNatural_writeNatural, byte.isLt,
    dite_true]
  rfl

/-- A position, an item and what follows them, said as one chunk, read back what they write
where the item is read back before any bytes and what follows reads back what it writes. -/
theorem placed_readsBack {carrier : Carriers} (formats : Formats carrier) (profile : Nat)
    (item following : GroundTy)
    (before : ∀ value rest, readValue formats profile item
      (writeValue formats profile item value ++ rest) = some (value, rest))
    (after : ∀ value, readValue formats profile following
      (writeValue formats profile following value) = some (value, [])) :
    ∀ placed, readValue formats profile (.tuple [.nat, item, following])
      (writeValue formats profile (.tuple [.nat, item, following]) placed) =
        some (placed, []) := by
  rintro ⟨position, value, last, ⟨⟩⟩
  change Nat at position
  simp only [writeValue, readValue, writeAll, readAll, List.append_nil,
    Quod.Datum.Bytes.readNatural_writeNatural, before value, after last]
  rfl

/-- **The chunk of an opening reads back what it writes** where the format of its item reads
back what it writes before any bytes. In the chunk the item stands before the digests of the
siblings, so a format of the item that reads back only where nothing follows does not give
this: the tests carry such a format, at which the honest run of the prover and the verifier in
hand refuses. -/
theorem opened_readsBack {carrier : Carriers} (formats : Formats carrier) (profile width : Nat)
    (item : Ty) (depth : Nat)
    (before : ∀ value rest, readValue formats profile (item.eval [] [] [])
      (writeValue formats profile (item.eval [] [] []) value ++ rest) = some (value, rest)) :
    ∀ opening, readValue formats profile ((openedType width item depth).eval [] [] [])
      (writeValue formats profile ((openedType width item depth).eval [] [] []) opening) =
        some (opening, []) := by
  rw [openedType_eval]
  refine placed_readsBack formats profile _ _ before fun siblings => ?_
  have whole := readValue_writeValue_sequence formats profile
    (fun _ => digest_readsBefore formats profile width) siblings []
  rw [List.append_nil] at whole
  exact whole

/-! ## The law -/

/-- **The law of the prover's code at the prover and the verifier that the reader gives.** At a
view of an assembly whose first service is the line's hash at the deployment's sizes, supplied by
the line's unit, and whose second is the tree's hash, installed, with the prover's function
installed (`TreeProverInstallation`); at a kind of fixed vectors of an item and a length; where
the tree's reader gives a verifier of the stage's hearer and decision that is checked and cannot
stop, and a prover of them and a speaking group that takes the claim and a witness, at naturals
of the stage's count, its claim's type and the witness's type; where the stage's interaction at
names hears at most as many commitments as the commitment and the receipt keep handles; where the
formats at the profile accept nothing but what they write; where the format of an item at the
profile reads back what it writes; where the chunk of an opening at the kind's depth, as the
prover's code writes it, reads back what it writes; and where the prover in hand is checked code:
the prover and the verifier in hand obey the law of acceptance
(`QuodLibrary.Provider.ProverAccepts`), at the tree's verifier's side and opener at chunks, the
leaves of a vector, the chunk of a digest, the root of the verifier's line, the kind's label and
openings, and the stage's roles.

It is the law of the provider's prover (`QuodLibrary.Provider.providerProverLaw`) at the tree's
programs, the tree's share of the verifier's side (`treeShare`) and its share of the prover
(`treeProverShare`), the kind declared by the check of the verifier in hand: a commitment, a
digest, reads back from its chunk before any bytes (`digest_readsBefore`), and an opening by the
condition on its chunk.

The prover in hand is the wrapper around the speaking group's program, and the check of the
speaking group alone does not check it: a speaking group may perform an operation that the
wrapper answers with no package, the `send` of another kind. A goal of completeness that a model
covers runs a prover that is checked code, so the condition holds wherever such a goal is
stated.

The law takes no condition on the origin of handles. At a speaking group or a hearer that makes
its handle itself, and at a decision that makes a handle or provides the kind's query itself,
the code and the compiled interaction agree: the tests carry each case, evaluated. It holds
where the transcript at payloads compiles, which asks nothing of the commitments: two payloads
committed may have one root. The theory's table and the answers of the verifier in hand answer
a query at the name of its handle, and so does the record of the code: it keeps, at each
handle, the positions asked at its name, so where two handles have one root each opens the
positions asked at its own name. The tests carry both cases, evaluated: two payloads of one
root, the second asked where they differ, and one payload said twice, each handle asked at a
position of its own. -/
theorem treeProverLaw
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (QuodLibrary.Transport.hash lineWidth lineCapacity).key =
      some (QuodLibrary.Transport.hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [QuodLibrary.Transport.port lineWidth lineCapacity]
      (QuodLibrary.Transport.linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (installed : TreeInstallation a.library.interpretation width)
    (prover : TreeProverInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision speaker : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (verify prove : Resolved)
    (inHand : providerInHand (treeCode profile width item length) purpose profile lineWidth
      lineCapacity handles openings signature hearer decision kind item length = some verify)
    (proved : proverInHand purpose profile lineWidth lineCapacity width handles openings
      signature hearer decision speaker kind item length = some prove)
    (checked : verify.checked v = true) (stops : verify.stopFree = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    {claimSlot witnessType : Ty}
    (spoken : speaker.signature.parameters = [claimSlot, witnessType]) (witness : GroundTy)
    (witnessed : witnessType.eval (naturals ++ List.range signature.roles.length) [] [] = witness)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, []))
    (readsOpenings : ∀ opening, readValue a.library.interpretation.formats profile
      ((openedType width item (depthOf length)).eval [] [] [])
      (writeValue a.library.interpretation.formats profile
        ((openedType width item (depthOf length)).eval [] [] []) opening) = some (opening, []))
    (checkedProver : prove.checked v = true) :
    ProverAccepts a (chunkChecking a.library.interpretation profile width)
      (chunkOpener a.library.interpretation profile width) ⟨kind.key, [], []⟩
      (vectorLeaves a.library.interpretation profile length ⟨kind.key, [], []⟩)
      (digestChunk a.library.interpretation profile width)
      (providerRoot (treeCode profile width item length) purpose profile lineWidth lineCapacity
        handles openings signature hearer decision kind item length)
      profile (openingsAt ⟨kind.key, [], []⟩ openings) signature.roles.length hearer decision
      speaker verify prove naturals claim witness :=
  have declared := providerInHand_declared (treeCode profile width item length) purpose profile
    handles openings signature hearer decision kind item length verify inHand checked
  providerProverLaw a valid lineFound lineServed lineSupplied
    (treeProverPrograms profile width item length openings)
    (chunkChecking a.library.interpretation profile width)
    (chunkOpener a.library.interpretation profile width)
    purpose profile handles openings signature hearer decision speaker kind item length shaped
    (treeShare a installed leafFound nodeFound served profile kind item length shaped declared
      readsItems)
    (treeProverShare a installed leafFound nodeFound served profile kind item length openings
      shaped declared readsItems prover)
    verify prove inHand proved checked stops naturals counted claim typed spoken witness
    witnessed bounded canonical
    (fun com => by
      have before := digest_readsBefore a.library.interpretation.formats profile width com []
      rwa [List.append_nil] at before)
    (by
      have reads := readsOpenings
      rw [openedType_eval] at reads
      exact reads)
    checkedProver

end

end QuodLibrary.Tree
