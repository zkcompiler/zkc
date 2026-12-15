module

public import QuodLibrary.Tree.Law
public import QuodLibrary.Tree.Spec
public import QuodLibrary.Tree.Wrapper
public import Demonstrandum.Bridge.ProviderEntry
public import Demonstrandum.Bridge.Transport
public import Demonstrandum.Bridge.VectorLayout
public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Provider.Wire
public import Demonstrandum.Theory.Compose.Seq
public import Mathlib.Logic.Equiv.List
import Quod.Bytes.Natural.Laws

/-!
# The law of the tree's code

The verifier that the tree's reader gives runs the stage's hearer under the receipt, over the
chunks of the line, and then the decision under the answers and the check of each opening
(`verdictUnder`). In the theory, that is the interaction at names of the stage, compiled by the
tree provider (`treeProvider`): its hearing hears each oracle message as a commitment and then
the openings of each handle, and its decision checks each opening against its root and answers
the decision's queries from the openings checked.

**The theory's provider at chunks.** A plain value is a chunk, as in the line's route: the
interaction at names hears chunks and reads each at the type of its node inside the hearing, a
commitment as a handle of its label (`namesOf`). A leaf is the bytes that the code hashes, the
format of an item at the deployment's profile; a commitment is a digest. An opening is the
chunk of the theory's opening, written one to one (`openingChunk`), and read back
(`chunkOpenings`); the code's value of an opening, the position, the item and the siblings from
the leaf up, reads as the theory's opening of the item's bytes with the siblings from the root
down (`readOpening`). A label's tree is at the depth of its sequence, a position is the natural
it is, and a leaf is answered by the item that its bytes are the format of (`treeLayout`).

**What the hearing gives, read back** (`heardBack`). The code's hearing gives the stage's
transcript and the receipt's state: the count of the handles made, their roots and their
openings. It reads back as the compiled interaction's transcript, the stage's transcript with
the handles made at the kind's label and their roots, and the chunk of each opening, where
every handle that the transcript holds names a handle made; otherwise it reads back as nothing.
The hearing of wire messages is the code's hearing over chunks with what it gives read back,
and a rejection where it reads back as nothing (`wireHearing`); its transcripts are the compiled
interaction's.

**The law** (`TreeCodeLaw`). At every claim, the hearing of wire messages reads the compiled
hearing by position and one to one (`PositionalReading`): a chunk at a place of a plain value
as itself, a chunk of the digest's width at a place of a commitment as the commitment of the
place's label, and a chunk of an opening as the chunk of the opening that the code's value of it
reads as. So the route of the reading carries the non-interactive game over the hearing of wire
messages onto the committed game (`Provider.wireRoute`). And wherever what the hearing gives
reads back, the verdict after it does not reject at most as often as the compiled decision
accepts, in the world of the tree's hash at the same cache.

SKELETON: the law at the verifier that the reader gives is a hole (`tree.law`). It is stated
where what the interaction at names hears at a place, a plain value, a commitment of a label or
nothing more, is fixed by the values heard before it (`NamedInteraction.KindsByPlace`), since a
reader by position cannot see a coin; where the interaction hears at most as many commitments as
the receipt keeps handles (`Hearing.HandlesAtMost`), since past the bound the receipt rejects
and a rejection reads only a rejection; where the formats at the profile accept nothing but what
they write, so that the chunk of an opening is the format of the code's value of it; and where
the format of an item reads back what it writes, so that a leaf answers the item it holds.
The comparison that the entry at two services takes of the tree's verifier
(`ProviderTable.provider_entry_le`, at the line of chunks) is owed from this law and the
wrapper's equation of that verifier, and not stated: the line's equation
(`QuodLibrary.Transport.lineEntry_reads`) is at a table of one service, and the tree's verdict
asks the tree's hash.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## Digests and openings -/

section Values

variable {v : Vocabulary} (I : Interpretation v)

/-- A digest as a value of the type of a digest. -/
def digestValue (width : Nat) (digest : Digest width) : El I.carrier (digestType width) :=
  cast (digest_values I.carrier width [] []) digest

/-- A value of the type of a digest as a digest. -/
def digestOfValue (width : Nat) (value : El I.carrier (digestType width)) : Digest width :=
  cast (digest_values I.carrier width [] []).symm value

/-- Digests from their universal values; none where one is not a digest. -/
def readDigests (width : Nat) (values : List (Val I.carrier)) : Option (List (Digest width)) :=
  values.mapM fun value => (decode I.carrier (digestType width) value).map (digestOfValue I width)

/-- Digests in their universal form. -/
def writeDigests (width : Nat) (digests : List (Digest width)) : List (Val I.carrier) :=
  digests.map fun digest => encode I.carrier _ (digestValue I width digest)

theorem readDigests_writeDigests (width : Nat) (digests : List (Digest width)) :
    readDigests I width (writeDigests I width digests) = some digests := by
  induction digests with
  | nil => rfl
  | cons digest rest held =>
    simp only [readDigests, writeDigests, List.map_cons, List.mapM_cons] at held ⊢
    rw [held]
    simp [digestOfValue, digestValue]

/-- The bytes of an item: its format at the profile. -/
def itemBytes (profile : Nat) (item : GroundTy) (value : El I.carrier item) : ByteArray :=
  ⟨(writeValue I.formats profile item value).toArray⟩

/-- An opening read from the code's value of an opening, the position, the item and the
siblings from the leaf up: the bytes of the item and the siblings from the root down. -/
def readOpening (profile width : Nat) (item : GroundTy) :
    Val I.carrier → Option (TreeOpening ByteArray (Digest width))
  | .tuple [.nat position, leaf, .sequence siblings] => do
    let value ← decode I.carrier item leaf
    let siblings ← readDigests I width siblings.toList
    pure ⟨position, itemBytes I profile item value, siblings.reverse⟩
  | _ => none

end Values

/-! ## The chunk of an opening -/

section Chunks

/-- An opening as naturals: the position, the bytes of the leaf, and the bytes of each
sibling. -/
def openingNaturals {width : Nat} (opening : TreeOpening ByteArray (Digest width)) :
    ℕ × List ℕ × List (List ℕ) :=
  (opening.position, opening.leaf.data.toList.map UInt8.toNat,
    opening.siblings.map fun digest => List.ofFn fun index => (digest index).val)

/-- An opening from naturals, the inverse of `openingNaturals` on what it gives. -/
def openingOfNaturals {width : Nat} (naturals : ℕ × List ℕ × List (List ℕ)) :
    TreeOpening ByteArray (Digest width) :=
  ⟨naturals.1, ⟨(naturals.2.1.map Nat.toUInt8).toArray⟩,
    naturals.2.2.map fun bytes index => ⟨bytes.getD index.val 0 % 256, Nat.mod_lt _ (by omega)⟩⟩

theorem openingOfNaturals_openingNaturals {width : Nat}
    (opening : TreeOpening ByteArray (Digest width)) :
    openingOfNaturals (openingNaturals opening) = opening := by
  obtain ⟨position, ⟨leaf⟩, siblings⟩ := opening
  simp only [openingOfNaturals, openingNaturals, List.map_map, TreeOpening.mk.injEq, true_and]
  constructor
  · congr 1
    rw [← Array.toList_inj]
    simp [Function.comp_def, UInt8.ofNat_toNat]
  · conv => rhs; rw [← List.map_id siblings]
    refine List.map_congr_left fun digest _ => funext fun index => Fin.ext ?_
    simp [List.getD_eq_getElem?_getD, index.isLt, Nat.mod_eq_of_lt (digest index).isLt]

/-- Openings as naturals, one to one. -/
@[instance_reducible] def openingEncodable (width : Nat) :
    Encodable (TreeOpening ByteArray (Digest width)) :=
  Encodable.ofLeftInverse openingNaturals openingOfNaturals openingOfNaturals_openingNaturals

/-- **The chunk of an opening**: the format of the natural that names it. -/
def openingChunk {width : Nat} (opening : TreeOpening ByteArray (Digest width)) : List UInt8 :=
  Quod.Datum.Bytes.writeNatural ((openingEncodable width).encode opening)

/-- The opening that a chunk is the chunk of; none where it is no chunk of an opening. -/
def chunkOpening (width : Nat) (chunk : List UInt8) :
    Option (TreeOpening ByteArray (Digest width)) :=
  match Quod.Datum.Bytes.readNatural chunk with
  | some (named, []) => (openingEncodable width).decode named
  | _ => none

theorem chunkOpening_openingChunk {width : Nat}
    (opening : TreeOpening ByteArray (Digest width)) :
    chunkOpening width (openingChunk opening) = some opening := by
  have read := Quod.Datum.Bytes.readNatural_writeNatural
    ((openingEncodable width).encode opening) []
  rw [List.append_nil] at read
  simp only [chunkOpening, openingChunk, read]
  exact @Encodable.encodek _ (openingEncodable width) opening

/-- **The format of an opening** at chunks: the chunk of an opening, read back. -/
def chunkOpenings (width : Nat) : OpeningFormat (List UInt8) ByteArray (Digest width) where
  write := openingChunk
  read := chunkOpening width
  read_write := chunkOpening_openingChunk

end Chunks

section Values

variable {v : Vocabulary} (I : Interpretation v)

/-- **The layout of a label's tree** at the code's values: the depth of its sequence, the
position that a natural is, and the item that a leaf's bytes are the format of. -/
noncomputable def treeLayout (profile : Nat) :
    TreeLayout OracleLabel (QueryPosition I) (AnswerOf I) ByteArray where
  depth := vectorDepth v
  index := vectorIndex I
  reply label position leaf :=
    (chunkReader I profile (label.answer v) leaf.data.toList).getD
      (someAnswer (I := I) position.property)

/-- **The tree provider at chunks.** -/
noncomputable abbrev treeProvider (profile width : Nat) :=
  Provider.tree (CoinType := CoinTypeOf v) (Coin := CoinOf I) (chunkOpenings width)
    (treeLayout I profile)

/-- A heard value at chunks read at a type: a plain chunk by the format at the profile, where
what it reads as holds no handle, and a commitment as a handle of its label. -/
def heardChunk (profile : Nat) : Reader I (Heard (List UInt8) OracleLabel (Name OracleLabel)) :=
  fun type heard =>
    match heard with
    | .plain chunk => (chunkReader I profile type chunk).filter fun value =>
        !(encode I.carrier type value).holdsHandle
    | .oracle label name =>
      decode I.carrier type (.handle label.kind label.naturals label.types name)

/-- At the type of a handle of a label, a plain chunk reads as nothing, and so does a commitment
of another label. -/
theorem heardChunk_handle (profile : Nat) (label : OracleLabel)
    (heard : Heard (List UInt8) OracleLabel (Name OracleLabel))
    (other : heard.kind ≠ some label) :
    heardChunk I profile (.handle label.kind label.naturals label.types) heard = none := by
  cases heard with
  | plain chunk => simp [heardChunk, chunkReader, readValue]
  | oracle found name =>
    show decode I.carrier _ (.handle found.kind found.naturals found.types name) = none
    cases read : decode I.carrier (.handle label.kind label.naturals label.types)
        (.handle found.kind found.naturals found.types name) with
    | none => rfl
    | some value =>
      have same := decode_handle (carrier := I.carrier) _ (by rw [read]; rfl)
      refine absurd ?_ other
      obtain ⟨kind, naturals, types⟩ := found
      obtain ⟨kind', naturals', types'⟩ := label
      simp only [GroundTy.handle.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      rfl

/-- **The interaction at names of a hearer and a decision of code, at chunks**: the hearer's
values read from chunks inside its hearing, as the line's interaction reads them. -/
noncomputable def namesOf (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (claim : GroundTy) :
    NamedInteraction (List UInt8) OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (El I.carrier claim) (Val I.carrier) (Val I.carrier) where
  hearing stated := hearingOfBy I (heardChunk I profile)
    (meaning I hearer naturals [encode I.carrier claim stated])
  decision stated view :=
    decidingOf I (meaning I decision naturals [encode I.carrier claim stated, view])

/-- The openings of each handle: as many as the receipt keeps at the kind's label, and none at
another. -/
def openingsAt (label : OracleLabel) (openings : Nat) (other : OracleLabel) : Nat :=
  if other = label then openings else 0

end Values

/-! ## What the hearing gives, read back -/

mutual

/-- Whether every handle that a universal value holds names one below a count. -/
def namesBelow {carrier : Carriers} (count : Nat) : Val carrier → Bool
  | .bool _ | .nat _ | .bytes _ | .primitive _ _ => true
  | .sequence ⟨items⟩ => allNamesBelow count items
  | .tuple items => allNamesBelow count items
  | .inject _ payload => namesBelow count payload
  | .handle _ _ _ name => decide (name < count)
termination_by structural value => value

/-- Whether every handle that the values of a list hold names one below a count. -/
def allNamesBelow {carrier : Carriers} (count : Nat) : List (Val carrier) → Bool
  | [] => true
  | value :: rest => namesBelow count value && allNamesBelow count rest
termination_by structural values => values

end

section Back

variable {v : Vocabulary} (I : Interpretation v)

/-- The root of a handle made, from its slot among the roots. -/
def rootOf (width : Nat) : Val I.carrier → Option (Digest width)
  | .inject 1 value => (decode I.carrier (digestType width) value).map (digestOfValue I width)
  | _ => none

/-- The openings of a handle made, from its slot among the openings. -/
def openedOf : Val I.carrier → Option (List (Val I.carrier))
  | .inject 1 (.sequence openings) => some openings.toList
  | _ => none

/-- **What the hearing under the receipt gives, read back** as a transcript of the compiled
interaction: the stage's transcript, the handles made at the kind's label with their roots, and
the chunk of each opening; nothing where a handle of the transcript names no handle made, or an
opening reads as no opening. -/
def heardBack (profile : Nat) (item : GroundTy) (label : OracleLabel) (width : Nat) :
    Val I.carrier → Option ((Val I.carrier × Handles OracleLabel fun _ => Digest width) ×
      List (List (List UInt8)))
  | .tuple [view, .tuple [.nat count, .sequence roots, .sequence table]] =>
    if namesBelow count view && count ≤ roots.size && count ≤ table.size then do
      let digests ← (roots.toList.take count).mapM (rootOf I width)
      let opened ← (table.toList.take count).mapM (openedOf I)
      let chunks ← opened.mapM fun openings => openings.mapM fun opening =>
        (readOpening I profile width item opening).map openingChunk
      pure ((view, digests.map fun digest => ⟨label, digest⟩), chunks)
    else none
  | _ => none

end Back

/-! ## The law -/

section Law

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed] {width : Nat}
  (a : ProviderTable v X Seed (Asked width) (Digest width))

/-- **The hearing of wire messages** of a hearing of code: its hearing over chunks, with what it
gives read back as a transcript of the compiled interaction, and a rejection where it reads back
as nothing. -/
noncomputable def wireHearing (profile : Nat) (item : GroundTy) (label : OracleLabel)
    (hearing verdict : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El a.library.interpretation.carrier claim) :
    Hearing (List UInt8) (CoinTypeOf v) (CoinOf a.library.interpretation)
      ((Val a.library.interpretation.carrier × Handles OracleLabel fun _ => Digest width) ×
        List (List (List UInt8))) :=
  ((chunkInteraction a.library.interpretation profile hearing verdict naturals claim).hearing
    stated).bind fun transcript =>
      match heardBack a.library.interpretation profile item label width transcript with
      | some compiled => .done compiled
      | none => .reject

/-- The compiled hearing of the stage at the tree provider at chunks. -/
noncomputable def compiledHearing (profile : Nat) (label : OracleLabel) (openings : Nat)
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy) :=
  ((treeProvider a.library.interpretation profile width).compile (openingsAt label openings)
    (namesOf a.library.interpretation profile hearer decision naturals claim)).hearing

/-- **The law of the tree's code** at a hearing of code (the stage's hearer under a receipt) and
a verdict of code (the decision under the answers, and then the check of each opening), over the
tree provider at chunks, the kind's label and its openings, at a view of an assembly whose second
service is the tree's hash.

* `reading`: the hearing of wire messages reads the compiled hearing by position and one to
  one, so that the route of the reading carries its non-interactive game onto the committed
  game (`Provider.wireRoute`);
* `decides`: at every end of the hearing over chunks whose transcript reads back, the verdict of
  code does not reject at most as often as the compiled decision accepts, in the world of the
  tree's hash at the same cache. -/
structure TreeCodeLaw (profile : Nat) (item : GroundTy) (label : OracleLabel) (openings : Nat)
    (hearer decision hearing verdict : Resolved) (naturals : List Nat) (claim : GroundTy) :
    Type where
  reading : PositionalReading (wireHearing a profile item label hearing verdict naturals claim)
    (compiledHearing a profile label openings hearer decision naturals claim)
  decides : ∀ stated (chunks : Path (List UInt8) (CoinTypeOf v) (CoinOf a.library.interpretation))
    transcript,
    ((chunkInteraction a.library.interpretation profile hearing verdict naturals claim).hearing
      stated).advance chunks = some (.done transcript) →
    ∀ compiled, heardBack a.library.interpretation profile item label width transcript =
      some compiled →
    ∀ lineCache hashCache,
      Pr{let accepted ← ((notRejected <$> a.model.runs verdict naturals
        [encode a.library.interpretation.carrier claim stated, transcript]).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← ((treeProvider a.library.interpretation profile width).verdict
        (openingsAt label openings) (namesOf a.library.interpretation profile hearer decision
          naturals claim) (TreeHash ByteArray (Digest width)).randomOracle (fun _ => False)
          hashCache stated [] compiled ()).run' hashCache}[accepted = true]

end Law

end

public section

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed] {width : Nat}

set_option warn.sorry false in
/-- **The law of the tree's code at the verifier that the reader gives.** At a view of an
assembly whose second service is the tree's hash, installed; at a kind of fixed vectors of an
item and a length; where the tree's reader gives a verifier of the stage's hearer and decision,
at naturals of the stage's count and its claim's type; where what the stage's interaction at
names hears at a place is fixed by the values heard before it, so that a reader by position can
read each chunk; where it hears at most as many commitments as the receipt keeps handles; where
the formats at the profile accept nothing but what they write; and where the format of an item
at the profile reads back what it writes, so that a leaf answers the item it holds: the hearing
under the receipt and the verdict after it obey the law of the tree's code, over the tree
provider at chunks, the kind's label and the openings of each handle.

HOLE(tree.law): the reading, node by node, from the steps of the hearing under the receipt: the
hearer's nodes as in the line's law (`hearingAtBy_reads`), a chunk at a place of a plain value
read as itself, and at a place of a commitment of the kind, where the receipt hears the root as a
digest and names the handle by the count, read as the commitment of the root, as the compiled
hearing names it by the handles before; then the openings of each handle made, each chunk that
the code reads at the type of an opening read as the chunk of the opening that its value reads
as, one to one where the formats accept nothing but what they write and an item's format reads
back; and what the hearing gives read back. The reader of a place is fixed by the chunks before
it, since `kindAt` fixes the kind there. The agreement of the verdicts from the law of the check
of a path (`pathCheck_meaning`) at each opening, the answers from the first opening of a root
at the position as the theory's table answers, and the decision, which asks nothing of the world,
before or after the checks alike. -/
noncomputable def treeCodeLaw
    (a : ProviderTable v X Seed (Asked width) (Digest width))
    (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (purpose : List UInt8) (profile lineWidth lineCapacity handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (verify : Resolved)
    (inHand : providerInHand purpose profile lineWidth lineCapacity width handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (kindAt : El a.library.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.library.interpretation profile hearer decision naturals
      claim).KindsByPlace kindAt)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, [])) :
    TreeCodeLaw a profile (item.eval [] [] []) ⟨kind.key, [], []⟩ openings hearer decision
      (hearingUnder (Deployment.codeVocabulary decision) signature hearer
        (receiptOf (Deployment.codeVocabulary decision) width handles openings kind item length)
        width item length handles openings)
      (verdictUnder profile (Deployment.codeVocabulary decision) signature
        (decidingUnder (Deployment.codeVocabulary decision) signature decision
          (answersOf (Deployment.codeVocabulary decision) width handles openings kind item
            length) width item length handles openings)
        width item length handles openings)
      naturals claim := sorry

end

end QuodLibrary.Tree
