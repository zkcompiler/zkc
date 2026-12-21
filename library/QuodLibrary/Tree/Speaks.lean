module

public import QuodLibrary.Tree.Compiled
public import QuodLibrary.Provider.Prover.Speaks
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
it.

**What the tree gives the law.** The payload of a vector is the leaves that the commitment
hashes (`vectorLeaves`: the item's bytes at each position, the last item past the length). The
chunk of a commitment is the format of its digest (`digestChunk`). The verifier's side and the
opener are the theory's, at chunks (`chunkChecking`, `chunkOpener`).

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

SKELETON: the law at the prover and the verifier that the reader gives is a hole (`tree.prover`).
It is stated where the two services are as in the law of the verifier's code, the verifier is
checked and cannot stop, the speaking group takes the claim and one witness, the stage's
interaction at names hears at most as many commitments as the code keeps handles, the formats at
the profile accept nothing but what they write, the format of an item reads back what it writes,
the chunk of an opening, as the prover's code writes it, reads back what it writes, and the
prover in hand is checked code. The condition on the chunk is one of its own: in the chunk the
item stands before the digests of the siblings, and a format of the item that reads back only
where nothing follows meets every other condition while the honest run refuses (the tests carry
it); a format of the item that reads back before any bytes gives it (`opened_readsBack`). The
check of the prover in hand is asked because the wrapper around a checked speaking group is not
always checked code: a speaking group may send a payload of another kind, which the wrapper
answers with no package; the generated prover of a goal of completeness that a model covers is
checked code (`Model.prover_checked_of_covered`). The conditions exclude those failures; that
they suffice is what the hole owes. What the hole owes is in its marker: the speaking group's
run under the commitment, the decision's run under the record with the openings said, and the
verifier's run.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodLibrary.Provider

@[expose] public section

/-! ## What the tree gives the law -/

section Speaker

variable {v : Vocabulary} (I : Interpretation v)

/-- The payload of a label at the tree provider at chunks: the leaves of its tree. -/
abbrev TreePayload (profile : Nat) : OracleLabel → Type :=
  fun label => Fin (2 ^ (treeLayout I profile).depth label) → ByteArray

/-- The item of a vector at a position, in its universal form. -/
def itemOf (vector : Val I.carrier) (position : Nat) : Val I.carrier :=
  match vector with
  | .sequence items => items.getD position (.tuple [])
  | _ => .tuple []

/-- **The leaves of a vector**, as the commitment hashes them: at each position of the tree, the
bytes of the item at that position, the item at the last position past the length. -/
def vectorLeaves (profile length : Nat) (label : OracleLabel) (vector : Val I.carrier) :
    TreePayload I profile label :=
  fun position =>
    ⟨(writeUniversal I.formats profile (itemOf I vector (min position.val (length - 1)))).toArray⟩

/-- **The chunk of a commitment of the tree**: the format of its digest at the profile. -/
def digestChunk (profile width : Nat) (digest : Digest width) : List UInt8 :=
  writeValue I.formats profile (digestType width) (digestValue I width digest)

/-- The verifier's side of the tree in the theory, at chunks. -/
noncomputable abbrev chunkChecking (profile width : Nat) :=
  treeChecking (chunkOpenings width) (treeLayout I profile)

/-- The opener of the tree in the theory, at chunks. -/
noncomputable abbrev chunkOpener (profile width : Nat) :=
  treeOpener (chunkOpenings width) (treeLayout I profile)

end Speaker

end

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

set_option warn.sorry false in
/-- **The law of the prover's code at the prover and the verifier that the reader gives.** At a
view of an assembly whose first service is the line's hash at the deployment's sizes, supplied by
the line's unit, and whose second is the tree's hash, installed; at a kind of fixed vectors of an
item and a length; where the tree's reader gives a verifier of the stage's hearer and decision
that is checked and cannot stop, and a prover of them and a speaking group that takes the claim
and a witness, at naturals of the stage's count, its claim's type and the witness's type; where
the stage's interaction at names hears at most as many commitments as the commitment and the
receipt keep handles; where the formats at the profile accept nothing but what they write; where
the format of an item at the profile reads back what it writes; where the chunk of an opening
at the kind's depth, as the prover's code writes it, reads back what it writes; and where the
prover in hand is checked code: the prover and the verifier in hand obey the law of acceptance
(`QuodLibrary.Provider.ProverAccepts`), at the tree's verifier's side and opener at chunks, the
leaves of a vector, the chunk of a digest, the root of the verifier's line, the kind's label
and openings, and the stage's roles.

The prover in hand is the wrapper around the speaking group's program, and the check of the
speaking group alone does not check it: a speaking group may perform an operation that the
wrapper answers with no package, the `send` of another kind. A goal of completeness that a model
covers runs a prover that is checked code, so the condition holds wherever such a goal is
stated.

The law takes no condition on the origin of handles. At a speaking group or a hearer that makes
its handle itself, and at a decision that makes a handle or provides the kind's query itself,
the code and the compiled interaction agree: the tests carry each case, evaluated. It is owed
where the transcript at payloads compiles, which asks nothing of the commitments: two payloads
committed may have one root. The theory's table and the answers of the verifier in hand answer
a query at the name of its handle, and so does the record of the code: it keeps, at each
handle, the positions asked at its name, so where two handles have one root each opens the
positions asked at its own name. The tests carry both cases, evaluated: two payloads of one
root, the second asked where they differ, and one payload said twice, each handle asked at a
position of its own.

HOLE(tree.prover): three parts, at a function of the tree's hash and a table of seeds that agree
with the caches that the run leaves.

The speaking group's run: the run of the prover in hand (`QuodLibrary.Provider.proverSpeaking`
under the line's sender) at a tagged claim and witness, from the state of two caches, is the
speaking group's program run against the line's chooser at the cells of the line at the root,
with the kind's `send` answered by the commitment (`QuodLibrary.Provider.commitPackage`, which
calls the tree's `keepCode` and `rootCode`): it says the chunk of each value said and the
digest of the root of the leaves of each vector said (`vectorLeaves`), which the compiled prover
says under the handler that commits at a function of the tree's hash that agrees with the cache
(`Provider.committing`, `Provider.said_committing`), names each handle by the count, as the wire
at names does (`QuodLibrary.Provider.classifyNames`), and, the compiled interaction ending along
the path, so the hearing at leaf payloads along the path at payloads, gives the transcript at which that hearing
ends, by the condition on what the program gives, at most `handles` commitments being said by
the condition on the hearing; it asks the line's hash only at the first coin of a block, at the
cell of the chunks said before it, and ends at the first coin that the slots do not draw.

The decision's run under the record: on that transcript, the decision under the record
(`QuodLibrary.Provider.recordPackage`) asks the kind's query at the handles that the transcript
names and answers each from the vector kept, as the compiled prover's queries
(`Provider.recorded`) read the payload; the positions recorded at a handle are those asked at
its name, within its openings by the condition that the transcript compiles, so the openings
that the tree's `openAskedCode` says at a handle are those of the theory's prover at its name
(`Provider.respond`, `paddedPositions`), written as the code writes them, which the verifier
reads back as the theory's openings, as in the law of the tree's code (`treeOpened`), the chunk
of an opening reading back what it writes.

The verifier's run: the hearing under the receipt hears what the prover said, draws the same
coins at the same cells of the line, so it asks no cell that the prover did not, and its verdict
accepts where the compiled decision accepts at the function of the tree's hash that agrees with
the second cache: the comparison of the law of the provider's code
(`QuodLibrary.Provider.CommitmentShare.compared`, the commitment's checks against the compiled
decision) read the other way, at a transcript that reads back. -/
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
      speaker verify prove naturals claim witness := sorry

end

end QuodLibrary.Tree
