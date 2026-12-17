module

public import QuodLibrary.Tree.Law
public import QuodLibrary.Tree.Spec
public import QuodLibrary.Tree.Wrapper
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Positions
public import Demonstrandum.Bridge.ProviderEntry
public import Demonstrandum.Bridge.Transport
public import Demonstrandum.Bridge.VectorLayout
public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Provider.Wire
public import Demonstrandum.Theory.Compose.Seq
public import Mathlib.Logic.Equiv.List
public import Quod.Datum.Check.Total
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
The code does not look at those names. At a hearer that is checked and makes no handle itself,
and a claim of data, the transcript holds only handles issued on the path, each at a commitment
of its label, so they are below the count (`namesOf_recorded`, from the theory's law of a
handle's origin at a reader that keeps names, `Provenance.recordedBy`).
The hearing of wire messages is the code's hearing over chunks with what it gives read back,
and a rejection where it reads back as nothing (`wireHearing`); its transcripts are the compiled
interaction's.

**The law** (`TreeCodeLaw`). It is what the two steps from the tree's verifier to the
committed game take. At every claim, the hearing of wire messages reads the compiled hearing by
position and one to one (`PositionalReading`): a chunk at a place of a plain value as itself, a
chunk of the digest's width at a place of a commitment as the commitment of the place's label,
and a chunk of an opening as the chunk of the opening that the code's value of it reads as. So
the route of the reading carries the non-interactive game over the hearing of wire messages onto
the committed game (`Provider.wireRoute`). And the run of the verifier in hand, on every tag,
claim and proof and from every pair of caches of the line's hash and the tree's, does not reject
at most as often as the compiled interaction is accepted over the hearing of wire messages at
tagged claims, replayed on the line at the root of that verifier at what the proof reads as
(`Provider.wireAccepts`): the comparison that the entry at two services takes
(`ProviderTable.provider_entry_le`), at the drawing of the line's slots (`lineSlots`).

**The route** (`treeRoute`). From the game of soundness of the verifier in hand at a view of an
installed assembly of the line's hash and the tree's, the entry at the two services
(`treeEntry`) and then the route of the law's reading give a route to the committed game of the
tree provider at chunks, at tagged claims, with the relation of a tagged claim the relation of
its claim (`taggedValid`). It takes the law and nothing else of the code; the built player keeps
to the line's cells at the line's charge and the tree's queries at the tree's charge, a class
apart from the cells.

SKELETON: the law at the verifier that the reader gives is a hole (`tree.law`). It is stated
where the first service of the view is the line's hash at the deployment's sizes, supplied by
the line's unit, and the second the tree's, installed; where the verifier is checked and cannot
stop, since a stop is no rejection of the verifier and a failure of the compiled decision; where
the stage's hearer, as it is before the receipt is under it, is checked and makes no handle
itself and the claim is of data: a hearer that makes a handle gives a transcript naming a handle
that the receipt never made, which the compiled hearing ends with and the read-back refuses, so
that no reading relates the two (the tests carry such a stage), and the condition is on the
stage's hearer, since the verifier in hand makes handles through its receipt. Two other hearers
that the compiled hearing would hear otherwise than the wire are outside the statement by its
checks: a hearer that hears a plain value at the type of a handle does not pass the ordinary
check, and at a hearer that hears a commitment of another kind, which the receipt does not
provide, the verifier in hand does not; where
the line writes as the tagged line at the root of the verifier in hand (`providerRoot`, which is
the root of the line in the verifier: `providerInHand_root`); where what the interaction at
names hears at a place, a plain value, a commitment of a label or nothing more, is fixed by the
values heard before it (`NamedInteraction.KindsByPlace`), since a reader by position cannot see
a coin; where the interaction hears at most as many commitments as the receipt keeps handles
(`Hearing.HandlesAtMost`), since past the bound the receipt rejects and a rejection reads only a
rejection; where the formats at the profile accept nothing but what they write, so that the
chunk of an opening is the format of the code's value of it; and where the format of an item
reads back what it writes, so that a leaf answers the item it holds. What the hole owes is in
its marker: the reading node by node, and the comparison from the wrapper's equation of the
tree's verifier, the line's comparison at a decision that asks the tree's hash, and the tree's
checks against the compiled decision.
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

/-- The reader of chunks keeps names: a plain chunk reads as a value that holds no handle, and
a commitment as the handle of its label and name. -/
theorem heardChunk_keepsNames (profile : Nat) : Provenance.KeepsNames (heardChunk I profile) := by
  intro allowed type heard value permitted found
  cases heard with
  | plain chunk =>
    simp only [heardChunk, Option.filter_eq_some_iff] at found
    exact Provenance.plain allowed _ (by simpa using found.2)
  | oracle label name =>
    rw [Provenance.reencode _ _ _ found]
    exact permitted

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

mutual

/-- A value whose handles are issued in a table names only handles below the table's length. -/
theorem namesBelow_of_issued {carrier : Carriers} {Handle : OracleLabel → Type}
    (table : Handles OracleLabel Handle) (start : Nat) :
    (value : Val carrier) → Provenance.Known (Provenance.Issued start table) value →
      namesBelow table.length value = true
  | .handle _ _ _ _, known => by
    obtain ⟨_, payload, found⟩ := known
    exact decide_eq_true (List.getElem?_eq_some_iff.mp found).1
  | .sequence ⟨items⟩, known | .tuple items, known => allNamesBelow_of_issued table start items known
  | .inject _ payload, known => namesBelow_of_issued table start payload known
  | .bool _, _ | .nat _, _ | .bytes _, _ | .primitive _ _, _ => rfl
termination_by structural value => value

/-- The values of a list whose handles are issued in a table name only handles below the table's
length. -/
theorem allNamesBelow_of_issued {carrier : Carriers} {Handle : OracleLabel → Type}
    (table : Handles OracleLabel Handle) (start : Nat) :
    (values : List (Val carrier)) → Provenance.Knows (Provenance.Issued start table) values →
      allNamesBelow table.length values = true
  | [], _ => rfl
  | value :: rest, known => Bool.and_eq_true_iff.mpr
      ⟨namesBelow_of_issued table start value known.1,
        allNamesBelow_of_issued table start rest known.2⟩
termination_by structural values => values

end

/-- **The stage's hearing gives only handles that it heard.** At a claim of data and a hearer
that is checked and makes no handle itself, on a returning path of the stage's interaction at
names over chunks, from any table: the table at the end is the table at the start and then the
commitments of the path; the transcript holds only handles issued on the path, each at a
commitment of its label; and so every handle that it holds names one below the table's length,
which is what the read-back of the hearing under the receipt asks (`heardBack`). -/
theorem namesOf_recorded {v : Vocabulary} {I : Interpretation v} [DecidableEq (CoinTypeOf v)]
    {Handle : OracleLabel → Type} {hearer decision : Resolved} {profile : Nat}
    {naturals : List Nat} {claim : GroundTy} {stated : El I.carrier claim}
    {transcript : Val I.carrier} {table last : Handles OracleLabel Handle}
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf v) (CoinOf I)}
    (claimData : claim.isData = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true)
    (reached : (Hearing.positioned table
      ((namesOf I profile hearer decision naturals claim).hearing stated)).advance path =
        some (.done (transcript, last))) :
    last = table ++ Heard.handles (Path.messages path) ∧
      Provenance.Known (Provenance.Issued table.length last) transcript ∧
      namesBelow last.length transcript = true := by
  have issued := Provenance.recordedBy (heardChunk_keepsNames I profile) hearerChecked hearerPlain
    (fun allowed => Provenance.plainList allowed _ (by
      simp [Val.anyHoldsHandle, holdsHandle_encode I.carrier claim claimData stated])) reached
  exact ⟨issued.1, issued.2, namesBelow_of_issued last table.length transcript issued.2⟩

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

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
    (Digest width))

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

/-- The interaction at names of the stage at tagged claims: a tag of the line with the claim,
read as the claim. -/
noncomputable def taggedNames (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (claim : GroundTy) :=
  (namesOf a.library.interpretation profile hearer decision naturals claim).comap
    (Prod.snd : List UInt8 × El a.library.interpretation.carrier claim → _)

/-- The hearing of wire messages at tagged claims. -/
noncomputable def taggedWire (profile : Nat) (item : GroundTy) (label : OracleLabel)
    (hearing verdict : Resolved) (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim) :=
  wireHearing a profile item label hearing verdict naturals claim tagged.2

/-- What a bound of the bias of the coins of a block drawn from the line's slots says: at every
hearing that draws, the draw of each block is within the ratio. -/
abbrev SlotsWithin [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (ratio : ENNReal) : Prop :=
  ∀ {Message Transcript : Type}
    (hearing : Hearing Message (CoinTypeOf v) (CoinOf a.library.interpretation) Transcript),
    hearing.atCoin = true →
      DrawWithin (slotDraw (Fin lineWidth → Fin 256) lineCapacity
        (slotCoin a.library.interpretation lineWidth)) ratio hearing

/-- The line's slots draw each block within the ratio of a slot of their width to the power of
their capacity, at every coin type (`Demonstrandum.slotDrawing`). -/
theorem slotsWithin [∀ type, SampleableType (CoinOf a.library.interpretation type)] :
    SlotsWithin a (slotRatio lineWidth ^ lineCapacity) :=
  fun hearing atCoin =>
    (slotDrawing a.library.interpretation lineWidth lineCapacity).within hearing atCoin

/-- **The drawing of the line's slots at the table's seed**, at a bound of the bias of a block:
the coin at an index of a block is decoded from the slot at that index, as the code draws it.
At the bound of the theory's slots (`Drawing.slots`), it is the theory's drawing of slots. -/
noncomputable def lineSlots [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (ratio : ENNReal) (within : SlotsWithin a ratio) :
    Drawing (CoinTypeOf v) (CoinOf a.library.interpretation) where
  Seed := QuodLibrary.Transport.Seed lineWidth lineCapacity
  draw := slotDraw (Fin lineWidth → Fin 256) lineCapacity
    (slotCoin a.library.interpretation lineWidth)
  ratio := ratio
  within := within

/-- **The law of the tree's code** at a hearing of code (the stage's hearer under a receipt), a
verdict of code (the decision under the answers, and then the check of each opening) and the
verifier in hand around them, over the tree provider at chunks, the kind's label and its
openings, at a view of an assembly whose first service is the line's hash and whose second is
the tree's, and at a line of tagged claims and chunks.

* `reading`: the hearing of wire messages reads the compiled hearing by position and one to
  one, so that the route of the reading carries its non-interactive game onto the committed
  game (`Provider.wireRoute`);
* `reads`: the comparison that the entry at two services takes
  (`ProviderTable.provider_entry_le`), at the drawing of the line's slots: for every tag, claim
  and proof and every pair of caches, the run of the verifier does not reject at most as often
  as the compiled interaction is accepted over the hearing of wire messages and the line, at
  the tag and the claim with the chunks that the proof reads as (`taggedRead`). -/
structure TreeCodeLaw [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (profile : Nat) (item : GroundTy) (label : OracleLabel) (openings : Nat)
    (hearer decision hearing verdict verify : Resolved) (naturals : List Nat) (claim : GroundTy)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8)
      ByteArray) :
    Type where
  reading : PositionalReading (wireHearing a profile item label hearing verdict naturals claim)
    (compiledHearing a profile label openings hearer decision naturals claim)
  reads : ∀ (ratio : ENNReal) (within : SlotsWithin a ratio)
      (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
      (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
      (hashCache : (Asked width →ₒ Digest width).QueryCache),
    Pr{let accepted ← ((notRejected <$> a.model.runs verify naturals
      (encodeAll a.model.interpretation.carrier _ submitted)).run'
        (a.state lineCache hashCache))}[accepted = true] ≤
    Pr{let accepted ← ((treeProvider a.library.interpretation profile width).wireAccepts
      (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
      (taggedWire a profile item label hearing verdict naturals claim) line
      (lineSlots a ratio within) (TreeHash ByteArray (Digest width)).randomOracle
      (taggedRead a.library.interpretation claim submitted) lineCache hashCache)}[accepted = true]

end Law

/-- **The root of the line of the verifier in hand**: the root that the line's reader computes
around the hearing under the receipt and the decision under the answers, at the stage's naturals
and the types of the claim, the heard transcript and the decided output. -/
def providerRoot (purpose : List UInt8) (profile lineWidth lineCapacity width handles
      openings : Nat) (signature : DescriptionSignature) (hearer decision : Resolved)
    (kind : KindDecl) (item : Ty) (length : Nat) : ByteArray :=
  let vocabulary := Deployment.codeVocabulary decision
  let state := providerState width item (depthOf length) handles openings
  QuodLibrary.Transport.lineRoot purpose profile lineWidth lineCapacity
    (hearingUnder vocabulary signature hearer
      (receiptOf vocabulary width handles openings kind item length) width item length handles
      openings)
    (decidingUnder vocabulary signature decision
      (answersOf vocabulary width handles openings kind item length) width item length handles
      openings)
    signature.naturals
    [signature.claim, heardType signature.transcript state, decidedType signature.output state] []

/-- The verifier in hand is the provider's wrapper around the line's verifier at the root above
and the check of a path: the line that the tagged line of the law writes at is the line of the
verifier in hand. -/
theorem providerInHand_root (purpose : List UInt8) (profile lineWidth lineCapacity width handles
      openings : Nat) (signature : DescriptionSignature) (hearer decision : Resolved)
    (kind : KindDecl) (item : Ty) (length : Nat) :
    providerInHand purpose profile lineWidth lineCapacity width handles openings signature hearer
        decision kind item length =
      let vocabulary := Deployment.codeVocabulary decision
      let state := providerState width item (depthOf length) handles openings
      let check := pathCheckAt profile width item
      let line := QuodLibrary.Transport.lineInstance
        (providerRoot purpose profile lineWidth lineCapacity width handles openings signature
          hearer decision kind item length) profile lineWidth lineCapacity
        (hearingUnder vocabulary signature hearer
          (receiptOf vocabulary width handles openings kind item length) width item length
          handles openings)
        (decidingUnder vocabulary signature decision
          (answersOf vocabulary width handles openings kind item length) width item length
          handles openings)
        signature.naturals
        [signature.claim, heardType signature.transcript state,
          decidedType signature.output state] []
      some (.mk (providerVerifier vocabulary signature.naturals signature.claim signature.output
        line.signature check.signature width item (depthOf length) handles openings) 0 [] []
        [(line, []), (check, [])] []) :=
  rfl

end

public section

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

set_option warn.sorry false in
/-- **The law of the tree's code at the verifier that the reader gives.** At a view of an assembly
whose first service is the line's hash at the deployment's sizes, supplied by the line's unit, and
whose second is the tree's hash, installed; at a kind of fixed vectors of an item and a length;
where the stage's hearer, before the receipt is under it, is checked and makes no handle itself,
and the claim's type is of data, so that the transcript holds only handles that the hearing
heard (`namesOf_recorded`); where the tree's reader gives a verifier of the stage's hearer and
decision that is checked and cannot stop, at naturals of the stage's count and its claim's type;
at a line that writes a tagged
claim and chunks as the tagged line at the root of that verifier; where what the stage's interaction
at names hears at a place is fixed by the values heard before it, so that a reader by position can
read each chunk; where it hears at most as many commitments as the receipt keeps handles; where the
formats at the profile accept nothing but what they write; and where the format of an item at the
profile reads back what it writes, so that a leaf answers the item it holds: the hearing under the
receipt, the verdict after it and the verifier obey the law of the tree's code, over the tree
provider at chunks, the kind's label and the openings of each handle.

HOLE(tree.law): two parts.

The reading, node by node, from the steps of the hearing under the receipt: the hearer's nodes as in
the line's law (`hearingAtBy_reads`), a chunk at a place of a plain value read as itself, and at a
place of a commitment of the kind, where the receipt hears the root as a digest and names the handle
by the count, read as the commitment of the root, as the compiled hearing names it by the handles
before; then the openings of each handle made, each chunk that the code reads at the type of an
opening read as the chunk of the opening that its value reads as, one to one where the formats
accept nothing but what they write and an item's format reads back; and what the hearing gives read
back, where every handle of the transcript names a handle made: the lemma that this step takes
is proved, from the hearer's condition, at the positioned hearing of the interaction at names
(`namesOf_recorded`), and its use is owed, with the receipt's count being the count of the
commitments heard. The reader of a place is fixed by the chunks before it, since `kindAt` fixes
the kind there.

The comparison, in three steps. The equation of the wrapper: the run of the provider's verifier
(`providerVerifier`) on a tag, a claim and a proof is the line's process (`lineProcess`) whose
decision is the meaning of the verdict of code (`providerVerdict`), since the two run the same
checks after the line's decision and after the decision under the answers. The line's comparison at
a decision that asks the second service: as `QuodLibrary.Transport.lineEntry_reads`, at the state of
the two caches, where the line's cells answer from the first cache and the verdict's queries of the
tree's hash from the second, the hearing under the receipt asking only `receive` and `coin`, as its
checked interface says, and ending with a verdict on every path, since the verifier is checked and
cannot stop (`Demonstrandum.meaning_neverStops`). And the tree's checks against the compiled
decision: at a transcript that reads back, the verdict does not reject at most as often as the
compiled decision accepts, from the law of the check of a path (`pathCheck_meaning`) at each
opening, the answers from the first opening of a root at the position as the theory's table answers,
and the decision, which asks nothing of the world, before or after the checks alike; at a transcript
that does not read back, the verdict rejects. The code does not look at the names of the transcript,
so that last step is owed at the count, the roots and the openings; that the names read back is
owed from the hearer's condition, as in the reading. -/
noncomputable def treeCodeLaw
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
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (verify : Resolved)
    (inHand : providerInHand purpose profile lineWidth lineCapacity width handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) (stops : verify.stopFree = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot purpose profile lineWidth lineCapacity width handles openings signature
        hearer decision kind item length) profile naturals claim)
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
      verify naturals claim line := sorry

/-- The relation of a tagged claim: some witness is in the relation with its claim. -/
@[expose] def taggedValid (I : Interpretation v) (relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) (tagged : List UInt8 × El I.carrier claim) : Prop :=
  ∃ witnessed : El I.carrier witness,
    relates I relation naturals
      [encode I.carrier claim tagged.2, encode I.carrier witness witnessed]

/-- **The entry of the tree's verifier**, over the law alone. At a view of an installed assembly of
the line's hash and the tree's hash, the game of soundness of the verifier at a tag, a claim and
the bytes of a proof is routed through the entry at the two services
(`ProviderTable.providerEntry`), whose built player keeps to the line's cells at the line's charge
and the tree's queries at the tree's charge (`treeHashed`, apart from `cells`), onto the
non-interactive game of the tree provider over the hearing of wire messages at tagged claims. The
comparison that the entry takes is the law's; the relation of a tagged claim is the relation of
its claim. -/
@[expose] noncomputable def treeEntry
    {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width)}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    {profile : Nat} {item : GroundTy} {label : OracleLabel} {openings : Nat}
    {hearer decision hearing verdict verify : Resolved} {naturals : List Nat} {claim : GroundTy}
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : TreeCodeLaw a profile item label openings hearer decision hearing verdict verify
      naturals claim line)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy) :
    Route (a.model.sound verify relation naturals claim .bytes witness)
      [(treeProvider a.library.interpretation profile width).nonInteractiveOver
        (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
        (taggedWire a profile item label hearing verdict naturals claim) line
        (lineSlots a ratio within) (TreeHash ByteArray (Digest width)).randomOracle ∅
        [(treeHashed, fun _ => true)]
        (taggedValid a.library.interpretation relation naturals claim witness)] :=
  a.providerEntry (lineSlots a ratio within) treeHashed (by decide) installed verify relation
    naturals claim .bytes witness (treeProvider a.library.interpretation profile width)
    (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
    (taggedWire a profile item label hearing verdict naturals claim) line
    (taggedValid a.library.interpretation relation naturals claim witness)
    (taggedRead a.library.interpretation claim) (fun _ => Iff.rfl) (law.reads ratio within)

/-- **From the tree's verifier to the committed game of the tree provider**, over the law alone:
the entry (`treeEntry`), and from the non-interactive game over the hearing of wire messages the
route of the law's reading (`Provider.wireRoute`) onto the committed game of the tree provider at
chunks. -/
noncomputable def treeRoute
    {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width)}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    {profile : Nat} {item : GroundTy} {label : OracleLabel} {openings : Nat}
    {hearer decision hearing verdict verify : Resolved} {naturals : List Nat} {claim : GroundTy}
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : TreeCodeLaw a profile item label openings hearer decision hearing verdict verify
      naturals claim line)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy) :
    Route (a.model.sound verify relation naturals claim .bytes witness)
      [(treeProvider a.library.interpretation profile width).committed (openingsAt label openings)
        (taggedNames a profile hearer decision naturals claim) (lineSlots a ratio within)
        (TreeHash ByteArray (Digest width)).randomOracle ∅ [(treeHashed, fun _ => true)]
        (taggedValid a.library.interpretation relation naturals claim witness)] :=
  (treeEntry installed law ratio within relation witness).substitute
    ((treeProvider a.library.interpretation profile width).wireRoute (openingsAt label openings)
      (taggedNames a profile hearer decision naturals claim)
      (taggedWire a profile item label hearing verdict naturals claim)
      (law.reading.comap Prod.snd) line (lineSlots a ratio within)
      (TreeHash ByteArray (Digest width)).randomOracle ∅ [(treeHashed, fun _ => true)]
      (taggedValid a.library.interpretation relation naturals claim witness))

end

end QuodLibrary.Tree
