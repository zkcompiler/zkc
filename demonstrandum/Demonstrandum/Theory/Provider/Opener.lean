module

public import Demonstrandum.Theory.Provider.Hashed

/-!
# The prover's side of a commitment over a hash, one commitment at a time

A commitment to vectors over a hash gives its prover's side at the grain of one commitment
(`Hashed.Opener`): what the prover keeps of a payload, the commitment, and what it says in the
opening phase at one commitment, for the positions of the vector asked there and the bound of
the label. What it says where fewer positions were asked than the bound is the commitment's
own: a tree says more openings of a position, a commitment whose one opening answers every
position says that opening again.

The prover's side of the provider is derived from it once (`Hashed.Opener.prover`): in the
opening phase it says, at the commitment of each name in order, what the opener says for the
positions of the queries recorded at that name (`Hashed.Checking.askedAt`).

The law of an opener (`Hashed.Opener.Opens`) is about one commitment, where the hash answers as
one function: it says as many values as the bound; each value passes the check against the
commitment, where the positions asked are positions of the label; and a position asked, within
the bound, is answered as the payload reads. The law of the provider's prover follows once
(`Hashed.Checking.provider_opens`): lists of values heard in turn end at the lists said one
after another, and the openings at a name are all of the payload at that name, so the table at
names answers each query as that payload reads, whatever the commitments of the other payloads
are.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- A list with its items changed, each then changed at its index, is the list with each item
changed at its index through both. -/
theorem mapIdx_map {Item Mid Last : Type} (change : Item → Mid) (indexed : Nat → Mid → Last)
    (items : List Item) :
    (items.map change).mapIdx indexed =
      items.mapIdx fun index item => indexed index (change item) := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

/-- A list changed at each index, and then changed, is the list changed at each index through
both. -/
theorem map_mapIdx {Item Mid Last : Type} (indexed : Nat → Item → Mid) (change : Mid → Last)
    (items : List Item) :
    (items.mapIdx indexed).map change =
      items.mapIdx fun index item => change (indexed index item) := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

/-- A list changed at each index by a change that reads no index is the list changed. -/
theorem mapIdx_const {Item Last : Type} (change : Item → Last) (items : List Item) :
    items.mapIdx (fun _ item => change item) = items.map change := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_mapIdx, List.getElem?_map]

namespace Hashed

/-- The prover's side of a commitment to vectors over a hash, one commitment at a time. -/
structure Opener (Query Digest Plain Label : Type) (Payload : Label → Type) where
  /-- What the prover keeps of a payload that it committed to. -/
  Kept : Label → Type
  /-- The commitment to a payload, and what the prover keeps of it. -/
  commit : (label : Label) → Payload label → OracleComp (Query →ₒ Digest) (Digest × Kept label)
  /-- What the prover says in the opening phase at the commitment of a payload: of the payload
  and what is kept of it, at the bound of the label, for the positions of the vector asked. -/
  said : (label : Label) → Payload label → Kept label → Nat → List Nat → List Plain

variable {Query Digest Plain Label : Type} {Position Reply Payload : Label → Type}

section Asked

variable [DecidableEq Label] (C : Checking Query Digest Plain Label Position Reply Payload)

/-- The positions of the vector that the queries recorded at a name of a label read, in the
order of the queries. -/
def Checking.askedAt (label : Label) (name : Nat)
    (asked : List ((label : Label) × Nat × Position label)) : List Nat :=
  asked.filterMap fun (query : (label : Label) × Nat × Position label) =>
    if query.1 = label ∧ query.2.1 = name then some (C.index query.1 query.2.2) else none

/-- A position asked at a name of a label is the position of the vector that a position of the
label reads. -/
theorem Checking.askedAt_position {label : Label} {name : Nat}
    {asked : List ((label : Label) × Nat × Position label)} {place : Nat}
    (member : place ∈ C.askedAt label name asked) :
    ∃ position : Position label, C.index label position = place := by
  obtain ⟨query, _, picked⟩ := List.mem_filterMap.mp member
  split at picked
  · next at_label =>
    obtain ⟨rfl, _⟩ := at_label
    exact ⟨query.2.2, Option.some.inj picked⟩
  · cases picked

/-- The position of a query recorded at a name is asked there. -/
theorem Checking.mem_askedAt {asked : List ((label : Label) × Nat × Position label)}
    {query : (label : Label) × Nat × Position label} (member : query ∈ asked) :
    C.index query.1 query.2.2 ∈ C.askedAt query.1 query.2.1 asked :=
  List.mem_filterMap.mpr ⟨query, member, by simp⟩

/-- No more positions are asked at a name of a label than queries are recorded at the label. -/
theorem Checking.length_askedAt_le (label : Label) (name : Nat)
    (asked : List ((label : Label) × Nat × Position label)) :
    (C.askedAt label name asked).length ≤
      asked.countP fun query => decide (query.1 = label) := by
  unfold Checking.askedAt
  rw [List.length_filterMap_eq_countP]
  refine List.countP_mono_left fun other _ picked => ?_
  by_cases at_label : other.1 = label ∧ other.2.1 = name
  · simp [at_label.1]
  · simp [at_label] at picked

end Asked

namespace Opener

variable [DecidableEq Label] (opener : Opener Query Digest Plain Label Payload)
  (C : Checking Query Digest Plain Label Position Reply Payload)

/-- What an opener says at the commitment of a name, of what was committed there. -/
def chunk (most : Label → Nat) (asked : List ((label : Label) × Nat × Position label))
    (name : Nat) (entry : (label : Label) × Digest × Payload label × opener.Kept label) :
    List Plain :=
  opener.said entry.1 entry.2.2.1 entry.2.2.2 (most entry.1) (C.askedAt entry.1 name asked)

/-- **The prover's side that an opener gives**, at a verifier's side: in the opening phase it
says, at the commitment of each name in order, what the opener says for the positions of the
queries recorded at that name. -/
def prover {CoinType : Type} {Coin : CoinType → Type} :
    Prover Query Digest Plain Label Position Payload Coin where
  Kept := opener.Kept
  commit := opener.commit
  respond := fun committed most asked =>
    Speaking.sayAll (committed.mapIdx (opener.chunk C most asked)).flatten

/-- **The law of an opener**, about one commitment, where the hash answers as one function. -/
structure Opens : Prop where
  /-- It says as many values as the bound. -/
  length : ∀ (label : Label) (payload : Payload label) (kept : opener.Kept label)
    (most : Nat) (positions : List Nat),
    (opener.said label payload kept most positions).length = most
  /-- Each value that it says of a payload committed passes the check against the commitment,
  where the positions asked are positions of the label. -/
  passes : ∀ (answers : QueryImpl (Query →ₒ Digest) Id) (label : Label)
    (payload : Payload label) (most : Nat) (positions : List Nat),
    (∀ place ∈ positions, ∃ position : Position label, C.index label position = place) →
    ∀ plain ∈ opener.said label payload
        (simulateQ answers (opener.commit label payload)).run.2 most positions,
      (simulateQ answers (C.verify label
        (simulateQ answers (opener.commit label payload)).run.1 plain).run).run = some ⟨⟩
  /-- A position asked, within the bound, is answered as the payload reads. -/
  answers : ∀ (answers : QueryImpl (Query →ₒ Digest) Id) (label : Label)
    (payload : Payload label) (most : Nat) (positions : List Nat) (position : Position label),
    C.index label position ∈ positions → positions.length ≤ most →
    (C.leafOpened (C.index label position) (opener.said label payload
      (simulateQ answers (opener.commit label payload)).run.2 most positions)).map
        (C.reply label position) = some (C.read label payload position)

end Opener

section Law

variable [DecidableEq Label] (C : Checking Query Digest Plain Label Position Reply Payload)
  {CoinType : Type} {Coin : CoinType → Type}

/-- The check of a provider over a hash, where the openings are as many as the handles and each
passes against its commitment: the table of the openings at the handles. -/
theorem Checking.provider_check (prover : Prover Query Digest Plain Label Position Payload Coin)
    (answers : QueryImpl (Query →ₒ Digest) Id) (handles : Handles Label fun _ => Digest)
    (opened : List (List Plain)) (lengths : opened.length = handles.length)
    (passes : (simulateQ answers ((handles.zip opened).forM fun entry =>
      entry.2.forM (C.verify entry.1.1 entry.1.2)).run).run = some ⟨⟩) :
    (simulateQ answers ((C.provider prover).check handles opened).run).run =
      some (C.table handles opened) := by
  have passed : (simulateQ answers (forM (handles.zip opened) fun entry =>
      forM entry.2 (C.verify entry.1.1 entry.1.2)).run).run = some ⟨⟩ := passes
  simp only [lengths, ite_true, OptionT.run_bind, Option.elimM, simulateQ_bind]
  simp [passed]

/-- **The prover that an opener gives passes the provider's check.** Where the opener keeps its
law, the provider of a commitment over a hash, at the prover's side that the opener gives, keeps
the law of the prover's side. -/
theorem Checking.provider_opens [DecidableEq CoinType]
    (opener : Opener Query Digest Plain Label Payload) (opens : opener.Opens C) :
    (C.provider (opener.prover C (Coin := Coin))).Opens := by
  intro answers payloads most asked choose members within
  let P := C.provider (opener.prover C (Coin := Coin))
  let chunkOf : Nat → (label : Label) × Payload label → List Plain := fun name entry =>
    opener.said entry.1 entry.2 (simulateQ answers (opener.commit entry.1 entry.2)).run.2
      (most entry.1) (C.askedAt entry.1 name asked)
  have speaks : P.respond (P.commitAll answers payloads) most asked =
      Speaking.sayAll ((payloads.mapIdx chunkOf).flatten) := by
    change Speaking.sayAll ((P.commitAll answers payloads).mapIdx
      (opener.chunk C most asked)).flatten = _
    congr 2
    exact mapIdx_map (fun entry : (label : Label) × Payload label =>
      (⟨entry.1, (P.commitOf answers entry).1, entry.2, (P.commitOf answers entry).2⟩ :
        (label : Label) × Digest × Payload label × opener.Kept label))
      (opener.chunk C most asked) payloads
  have counts : ((payloads.map (P.handleOf answers)).map fun handle => most handle.1) =
      (payloads.mapIdx chunkOf).map List.length := by
    rw [map_mapIdx, List.map_map]
    simp only [chunkOf, opens.length]
    rw [mapIdx_const]
    rfl
  change Ends (hearEach ((payloads.map (P.handleOf answers)).map fun handle => most handle.1))
    _ (Speaking.said (answering answers) _ (P.respond (P.commitAll answers payloads) most
      asked) [])
  rw [speaks, counts, Speaking.said_sayAll_alone]
  refine ⟨(), _, payloads.mapIdx chunkOf, rfl, hearEach_advance _, ?_⟩
  have rowAt : ∀ name entry, payloads[name]? = some entry →
      ((payloads.map (P.handleOf answers)).zip (payloads.mapIdx chunkOf))[name]? =
        some (P.handleOf answers entry, chunkOf name entry) := by
    intro name entry found
    rw [List.getElem?_zip_eq_some]
    simp [List.getElem?_map, List.getElem?_mapIdx, found]
  refine ⟨C.table (payloads.map (P.handleOf answers)) (payloads.mapIdx chunkOf), ?_, ?_⟩
  · refine C.provider_check _ answers _ _ (by simp) ?_
    refine forM_passes answers _ _ fun item member => ?_
    obtain ⟨name, found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨atHandle, atChunk⟩ := List.getElem?_zip_eq_some.mp found
    rw [List.getElem?_map] at atHandle
    rw [List.getElem?_mapIdx] at atChunk
    obtain ⟨entry, inPayloads, handleSame⟩ := Option.map_eq_some_iff.mp atHandle
    rw [inPayloads] at atChunk
    have chunkSame : chunkOf name entry = item.2 := Option.some.inj atChunk
    refine forM_passes answers _ _ fun plain inside => ?_
    rw [← chunkSame] at inside
    rw [← handleSame]
    exact opens.passes answers entry.1 entry.2 (most entry.1) _
      (fun _ member => C.askedAt_position member) plain inside
  · intro query member payload found
    have answered := opens.answers answers query.1 payload (most query.1)
      (C.askedAt query.1 query.2.1 asked) query.2.2 (C.mem_askedAt member)
      ((C.length_askedAt_le _ _ _).trans (within query.1))
    simp only [Checking.table, rowAt _ _ found, Option.bind_some]
    change Option.map _ (if query.1 = query.1 then _ else none) = _
    rw [ite_eq_left rfl]
    exact answered

end Law

end Hashed

end

end Demonstrandum
