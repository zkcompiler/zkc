module

public import QuodLibrary.Provider.Wrapper
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Program.Positions
public import Demonstrandum.Bridge.Provider.Entry
public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Bridge.Provider.VectorLayout
public import Demonstrandum.Theory.Provider.Hashed
public import Demonstrandum.Theory.Provider.Wire
public import Demonstrandum.Theory.Compose.Seq
public import Quod.Datum.Check.Total

/-!
# The law of a provider's code, and the route over it

The verifier that a provider's reader gives runs the stage's hearer under the receipt, over the
chunks of the line, and then the decision under the answers and the check of each opening
(`verdictUnder`). In the theory, that is the interaction at names of the stage, compiled by a
provider over a hash: its hearing hears each oracle message as a commitment and then the
openings of each handle, and its decision checks each opening against its commitment and
answers the decision's queries from the openings checked.

**The stage at chunks.** A plain value is a chunk, as in the line's route: the interaction at
names hears chunks and reads each at the type of its node inside the hearing, a commitment as a
handle of its label (`namesOf`).

**What the hearing gives, read back** (`heardBack`). The code's hearing gives the stage's
transcript and the receipt's state: the count of the handles made, their commitments and their
openings. At a commitment's readers of a commitment and of an opening, it reads back as the
compiled interaction's transcript, the stage's transcript with the handles made at the kind's
label and their commitments, and the plain value of each opening, where every handle that the
transcript holds names a handle made; otherwise it reads back as nothing. The code does not
look at those names. At a hearer that is checked and makes no handle itself, and a claim of
data, the transcript holds only handles issued on the path, each at a commitment of its label,
so they are below the count (`namesOf_recorded`, from the theory's law of a handle's origin at
a reader that keeps names, `Provenance.recordedBy`). The hearing of wire messages is the code's
hearing over chunks with what it gives read back, and a rejection where it reads back as
nothing (`wireHearing`); its transcripts are the compiled interaction's.

**The law** (`ProviderCodeLaw`), for any provider over a hash service and any reader of what
its hearing gives. It is what the two steps from the verifier to the committed game take. At
every claim, the hearing of wire messages reads the compiled hearing by position and one to one
(`PositionalReading`). So the route of the reading carries the non-interactive game over the
hearing of wire messages onto the committed game (`Provider.wireRoute`). And the run of the
verifier in hand, on every tag, claim and proof and from every pair of caches of the line's
hash and the provider's, accepts at most as often as the compiled interaction is accepted over
the hearing of wire messages at tagged claims, replayed on the line at the root of that
verifier at what the proof reads as (`Provider.wireAccepts`): the comparison that the entry at
two services takes (`ProviderTable.provider_entry_le`), at the drawing of the line's slots
(`lineSlots`). The comparison observes acceptance: a run that stops or faults is no acceptance,
so nothing is asked of whether the code can stop.

**The route** (`providerRoute`). From the game of soundness of the verifier in hand at a view
of an installed assembly of the line's hash and the provider's, the entry at the two services
(`providerEntry`) and then the route of the law's reading give a route to the committed game of
the provider, at tagged claims, with the relation of a tagged claim the relation of its claim
(`taggedValid`). It takes the law and nothing else of the code; the built player keeps to the
line's cells at the line's charge and the provider's queries at the provider's charge, a class
apart from the cells.

SKELETON: real. The law at the verifier that the reader gives is stated, for every commitment,
in `QuodLibrary.Provider.Share`.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## The stage at chunks -/

section Values

variable {v : Vocabulary} (I : Interpretation v)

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
  | .sequence ⟨items⟩, known | .tuple items, known =>
    allNamesBelow_of_issued table start items known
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

variable {v : Vocabulary} (I : Interpretation v) {D : Type}

/-- The commitment of a handle made, from its slot among the commitments, at a reader of a
commitment. -/
def comOf (comBack : Val I.carrier → Option D) : Val I.carrier → Option D
  | .inject 1 value => comBack value
  | _ => none

/-- The openings of a handle made, from its slot among the openings. -/
def openedOf : Val I.carrier → Option (List (Val I.carrier))
  | .inject 1 (.sequence openings) => some openings.toList
  | _ => none

/-- **What the hearing under the receipt gives, read back** as a transcript of the compiled
interaction, by a commitment's readers of a commitment and of an opening: the stage's
transcript, the handles made at the kind's label with their commitments, and the plain value of
each opening; nothing where a handle of the transcript names no handle made, or a commitment or
an opening reads as none. -/
def heardBack (comBack : Val I.carrier → Option D)
    (openedBack : Val I.carrier → Option (List UInt8)) (label : OracleLabel) :
    Val I.carrier → Option ((Val I.carrier × Handles OracleLabel fun _ => D) ×
      List (List (List UInt8)))
  | .tuple [view, .tuple [.nat count, .sequence commitments, .sequence table]] =>
    if namesBelow count view && count ≤ commitments.size && count ≤ table.size then do
      let coms ← (commitments.toList.take count).mapM (comOf I comBack)
      let opened ← (table.toList.take count).mapM (openedOf I)
      let plains ← opened.mapM fun openings => openings.mapM openedBack
      pure ((view, coms.map fun com => ⟨label, com⟩), plains)
    else none
  | _ => none

end Back

/-! ## The law -/

section Law

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [SampleableType D]
  (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
  {Com Payload : OracleLabel → Type}
  (P : Demonstrandum.Provider (A →ₒ D) (List UInt8) OracleLabel (CoinTypeOf v)
    (CoinOf a.library.interpretation) (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Com Payload)
  (back : Val a.library.interpretation.carrier →
    Option ((Val a.library.interpretation.carrier × Handles OracleLabel Com) × P.Opened))

/-- **The hearing of wire messages** of a hearing of code: its hearing over chunks, with what it
gives read back as a transcript of the compiled interaction, and a rejection where it reads back
as nothing. -/
noncomputable def wireHearing (profile : Nat) (hearing verdict : Resolved) (naturals : List Nat)
    (claim : GroundTy) (stated : El a.library.interpretation.carrier claim) :
    Hearing (List UInt8) (CoinTypeOf v) (CoinOf a.library.interpretation)
      ((Val a.library.interpretation.carrier × Handles OracleLabel Com) × P.Opened) :=
  ((chunkInteraction a.library.interpretation profile hearing verdict naturals claim).hearing
    stated).bind fun transcript =>
      match back transcript with
      | some compiled => .done compiled
      | none => .reject

/-- The compiled hearing of the stage at the provider. -/
noncomputable def compiledHearing (most : OracleLabel → Nat) (profile : Nat)
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy) :=
  (P.compile most (namesOf a.library.interpretation profile hearer decision naturals
    claim)).hearing

/-- The interaction at names of the stage at tagged claims: a tag of the line with the claim,
read as the claim. -/
noncomputable def taggedNames (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (claim : GroundTy) :=
  (namesOf a.library.interpretation profile hearer decision naturals claim).comap
    (Prod.snd : List UInt8 × El a.library.interpretation.carrier claim → _)

/-- The hearing of wire messages at tagged claims. -/
noncomputable def taggedWire (profile : Nat) (hearing verdict : Resolved) (naturals : List Nat)
    (claim : GroundTy) (tagged : List UInt8 × El a.library.interpretation.carrier claim) :=
  wireHearing a P back profile hearing verdict naturals claim tagged.2

/-- What a bound of the bias of the coins of a block drawn from the line's slots says: at every
hearing that draws, the draw of each block is within the ratio. -/
abbrev SlotsWithin [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (ratio : ENNReal) : Prop :=
  ∀ {Message Transcript : Type}
    (hearing : Hearing Message (CoinTypeOf v) (CoinOf a.library.interpretation) Transcript),
    hearing.atCoin = true →
      DrawWithin (slotDraw (Fin lineWidth → Fin 256) lineCapacity
        (slotCoin a.library.interpretation lineWidth)) ratio hearing

omit [DecidableEq A] [SampleableType D] in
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

/-- **The law of a provider's code.** What the two steps from the verifier that a provider's
reader gives to the committed game take, at a stage's hearer and decision, the hearing and the
verdict of code that the reader builds of them, the verifier in hand around them, over a
provider at chunks and the openings of each label, at a view of an assembly whose first service
is the line's hash and whose second is the provider's, at a reader of what the hearing gives,
and at a line of tagged claims and chunks.

* `reading`: the hearing of wire messages reads the compiled hearing by position and one to
  one, so that the route of the reading carries its non-interactive game onto the committed
  game (`Provider.wireRoute`);
* `reads`: the comparison that the entry at two services takes
  (`ProviderTable.provider_entry_le`), at the drawing of the line's slots: for every tag, claim
  and proof and every pair of caches, the run of the verifier accepts at most as often as the
  compiled interaction is accepted over the hearing of wire messages and the line, at the tag
  and the claim with the chunks that the proof reads as (`taggedRead`). -/
structure ProviderCodeLaw [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (most : OracleLabel → Nat) (profile : Nat)
    (hearer decision hearing verdict verify : Resolved) (naturals : List Nat) (claim : GroundTy)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8)
      ByteArray) :
    Type where
  reading : PositionalReading (wireHearing a P back profile hearing verdict naturals claim)
    (compiledHearing a P most profile hearer decision naturals claim)
  reads : ∀ (ratio : ENNReal) (within : SlotsWithin a ratio)
      (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
      (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
      (hashCache : (A →ₒ D).QueryCache),
    Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
      (encodeAll a.model.interpretation.carrier _ submitted)).run'
        (a.state lineCache hashCache))}[accepted = true] ≤
    Pr{let accepted ← (P.wireAccepts most
      (taggedNames a profile hearer decision naturals claim)
      (taggedWire a P back profile hearing verdict naturals claim) line
      (lineSlots a ratio within) (A →ₒ D).randomOracle
      (taggedRead a.library.interpretation claim submitted) lineCache hashCache)}[accepted = true]

end Law

/-! ## The root of the verifier in hand -/

section Root

variable (code : CommitmentCode)

/-- **The root of the line of the verifier in hand**: the root that the line's reader computes
around the hearing under the receipt and the decision under the answers, at the stage's naturals
and the types of the claim, the heard transcript and the decided output. -/
def providerRoot (purpose : List UInt8) (profile lineWidth lineCapacity handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl) (item : Ty)
    (length : Nat) : ByteArray :=
  let vocabulary := Deployment.codeVocabulary decision
  let state := stateOf code handles openings
  QuodLibrary.Transport.lineRoot purpose profile lineWidth lineCapacity
    (hearingUnder code vocabulary signature hearer
      (receiptOf code vocabulary handles openings kind) handles openings)
    (decidingUnder code vocabulary signature decision
      (answersOf code vocabulary handles openings kind item length) handles openings)
    signature.naturals
    [signature.claim, heardType signature.transcript state, decidedType signature.output state] []

/-- The verifier in hand is the provider's wrapper around the line's verifier at the root above
and the commitment's check: the line that the tagged line of the law writes at is the line of
the verifier in hand. -/
theorem providerInHand_root (purpose : List UInt8) (profile lineWidth lineCapacity handles
      openings : Nat) (signature : DescriptionSignature) (hearer decision : Resolved)
    (kind : KindDecl) (item : Ty) (length : Nat) :
    providerInHand code purpose profile lineWidth lineCapacity handles openings signature hearer
        decision kind item length =
      let vocabulary := Deployment.codeVocabulary decision
      let state := stateOf code handles openings
      let line := QuodLibrary.Transport.lineInstance
        (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
          hearer decision kind item length) profile lineWidth lineCapacity
        (hearingUnder code vocabulary signature hearer
          (receiptOf code vocabulary handles openings kind) handles openings)
        (decidingUnder code vocabulary signature decision
          (answersOf code vocabulary handles openings kind item length) handles openings)
        signature.naturals
        [signature.claim, heardType signature.transcript state,
          decidedType signature.output state] []
      some (.mk (providerVerifier vocabulary signature.naturals signature.claim signature.output
        line.signature code.check.signature code.com code.opening code.statics handles
        openings) 0 [] [] [(line, []), (code.check, [])] []) :=
  rfl

end Root

/-! ## The route over the law -/

section Route

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]

/-- The relation of a tagged claim: some witness is in the relation with its claim. -/
def taggedValid (I : Interpretation v) (relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) (tagged : List UInt8 × El I.carrier claim) : Prop :=
  ∃ witnessed : El I.carrier witness,
    relates I relation naturals
      [encode I.carrier claim tagged.2, encode I.carrier witness witnessed]

/-- **The entry of a provider's verifier**, over the law alone. At a view of an installed
assembly of the line's hash and the provider's hash, the game of soundness of the verifier at a
tag, a claim and the bytes of a proof is routed through the entry at the two services
(`ProviderTable.providerEntry`), whose built player keeps to the line's cells at the line's
charge and the provider's queries at the provider's charge, in a class apart from `cells`, onto
the non-interactive game of the provider over the hearing of wire messages at tagged claims.
The comparison that the entry takes is the law's; the relation of a tagged claim is the
relation of its claim. -/
noncomputable def providerEntry
    {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    {Com Payload : OracleLabel → Type}
    {P : Demonstrandum.Provider (A →ₒ D) (List UInt8) OracleLabel (CoinTypeOf v)
      (CoinOf a.library.interpretation) (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Com Payload}
    {back : Val a.library.interpretation.carrier →
      Option ((Val a.library.interpretation.carrier × Handles OracleLabel Com) × P.Opened)}
    {most : OracleLabel → Nat} {profile : Nat}
    {hearer decision hearing verdict verify : Resolved} {naturals : List Nat} {claim : GroundTy}
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : ProviderCodeLaw a P back most profile hearer decision hearing verdict verify naturals
      claim line)
    (hashed : Key) (apart : hashed ≠ cells)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy) :
    Route (a.model.sound verify relation naturals claim .bytes witness)
      [P.nonInteractiveOver most (taggedNames a profile hearer decision naturals claim)
        (taggedWire a P back profile hearing verdict naturals claim) line
        (lineSlots a ratio within) (A →ₒ D).randomOracle ∅ [(hashed, fun _ => true)]
        (taggedValid a.library.interpretation relation naturals claim witness)] :=
  a.providerEntry (lineSlots a ratio within) hashed apart installed verify relation
    naturals claim .bytes witness P most (taggedNames a profile hearer decision naturals claim)
    (taggedWire a P back profile hearing verdict naturals claim) line
    (taggedValid a.library.interpretation relation naturals claim witness)
    (taggedRead a.library.interpretation claim) (fun _ => Iff.rfl) (law.reads ratio within)

/-- **From a provider's verifier to the committed game of the provider**, over the law alone:
the entry (`providerEntry`), and from the non-interactive game over the hearing of wire messages
the route of the law's reading (`Provider.wireRoute`) onto the committed game of the provider at
chunks. -/
noncomputable def providerRoute
    {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    {Com Payload : OracleLabel → Type} [∀ label, DecidableEq (Com label)]
    {P : Demonstrandum.Provider (A →ₒ D) (List UInt8) OracleLabel (CoinTypeOf v)
      (CoinOf a.library.interpretation) (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Com Payload}
    {back : Val a.library.interpretation.carrier →
      Option ((Val a.library.interpretation.carrier × Handles OracleLabel Com) × P.Opened)}
    {most : OracleLabel → Nat} {profile : Nat}
    {hearer decision hearing verdict verify : Resolved} {naturals : List Nat} {claim : GroundTy}
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : ProviderCodeLaw a P back most profile hearer decision hearing verdict verify naturals
      claim line)
    (hashed : Key) (apart : hashed ≠ cells)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy) :
    Route (a.model.sound verify relation naturals claim .bytes witness)
      [P.committed most (taggedNames a profile hearer decision naturals claim)
        (lineSlots a ratio within) (A →ₒ D).randomOracle ∅ [(hashed, fun _ => true)]
        (taggedValid a.library.interpretation relation naturals claim witness)] :=
  (providerEntry installed law hashed apart ratio within relation witness).substitute
    (P.wireRoute most (taggedNames a profile hearer decision naturals claim)
      (taggedWire a P back profile hearing verdict naturals claim)
      (law.reading.comap Prod.snd) line (lineSlots a ratio within)
      (A →ₒ D).randomOracle ∅ [(hashed, fun _ => true)]
      (taggedValid a.library.interpretation relation naturals claim witness))

end Route

end

end QuodLibrary.Provider
