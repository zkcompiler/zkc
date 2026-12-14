module

public import Demonstrandum.Theory.Provider.Compile

/-! Providers at three shapes of protocol, and two kinds in one protocol.

A hash provider: a commitment of a vector of four bits is its digest under a hash, and the
opening phase hears the vectors of the commitments in order; the check hashes each and answers
a position of a commitment from the first vector opened at it. Its prover's law holds
(`hashProvider_opens`). The three shapes: a message read whole with one challenge, at the
trivial provider (`DemonstrandumTests.Theory.Provider.Route`); one oracle message under the
hash with one query at a position from a coin (`point`); two oracle messages, a folding of the
first into the second, with queries at positions from coins (`folding`). A provider whose
opening phase hears as many positions of each commitment as its label's bound
(`positionsProvider`) answers those and refuses a query at any other position, and a query
recorded over the bound is not answered. Two kinds in one protocol: the hash provider and a
provider that binds only, each lifted to the sum of their primitives, as one provider
(`twoKinds`). What breaks a provider: an answer otherwise than the payload extracted, at the
hash provider, and two answers that no one payload agrees with, at the binding provider; the
honest tables break neither. The deployed route at the hash provider, from a transfer and the
provider's theorem as hypotheses. -/

namespace DemonstrandumTests.Theory.Provider

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## The hash provider -/

/-- A vector of four bits. -/
abbrev Vec := Fin 4 → Bool

/-- A digest. -/
abbrev Digest := Fin 16

/-- A hash of vectors to digests. -/
abbrev HashSpec : OracleSpec.{0, 0} Vec := Vec →ₒ Digest

/-- One coin type, a position below four. -/
abbrev Positions : Unit → Type := fun _ => Fin 4

/-- Hearing a number of plain values, in order. -/
def hearList {Plain CoinType : Type} {Coin : CoinType → Type} (count : Nat) :
    Hearing Plain CoinType Coin (List Plain) :=
  (List.replicate count ()).foldr (fun _ rest => .hear fun value => rest.map (value :: ·))
    (.done [])

theorem hearList_zero {Plain CoinType : Type} {Coin : CoinType → Type} :
    hearList (Plain := Plain) (Coin := Coin) 0 = .done [] := rfl

theorem hearList_succ {Plain CoinType : Type} {Coin : CoinType → Type} (count : Nat) :
    hearList (Plain := Plain) (Coin := Coin) (count + 1) =
      .hear fun value => (hearList count).map (value :: ·) := rfl

/-- The table of vectors opened at handles: a position of the first vector opened at a
handle. -/
def tableOf (Label : Type) [DecidableEq Label] (handles : Handles Label fun _ => Digest)
    (opened : List Vec) : AnswerTable Label (fun _ => Digest) (fun _ => Fin 4) (fun _ => Bool) :=
  fun label digest position => ((handles.zip opened).lookup ⟨label, digest⟩).map (· position)

/-- The hash of a vector, asked. -/
def hashOf (vector : Vec) : OracleComp HashSpec Digest := liftM (HashSpec.query vector)

/-- The hash provider at any labels: a commitment is a digest, extracted as the first vector
hashed to it; the opening phase hears the vectors of the commitments in order, and the check
hashes each against its commitment. -/
def hashProvider (Label : Type) [DecidableEq Label] {CoinType : Type}
    {Coin : CoinType → Type} :
    Provider HashSpec Vec Label CoinType Coin (fun _ => Fin 4) (fun _ => Bool) (fun _ => Digest)
      (fun _ => Vec) where
  Opened := List Vec
  opening := fun handles _ => hearList handles.length
  check := fun handles opened =>
    if opened.length = handles.length then do
      let digests ← OptionT.lift (opened.mapM hashOf)
      if digests = handles.map (·.2) then pure (tableOf Label handles opened) else failure
    else failure
  read := fun _ vector position => vector position
  holding := fun _ => .extracts fun digest log =>
    match log.find? fun entry => decide (entry.2 = digest) with
    | some entry => entry.1
    | none => fun _ => false
  Kept := fun _ => Unit
  commit := fun _ vector => (fun digest => (digest, ())) <$> hashOf vector
  respond := fun committed _ _ path => (committed.map fun entry => entry.2.2.1)[path.length]?

/-! ## The law of the hash provider's prover -/

/-- A hearing process mapped, run with a speaker and a chooser, is the run mapped. -/
theorem spoken_map {Message CoinType Transcript Later : Type} {Coin : CoinType → Type}
    (speak : Path Message CoinType Coin → Option Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)
    (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.map change).spoken speak choose before =
        (hearing.spoken speak choose before).map change
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.map, Hearing.spoken]
    cases speak before with
    | none => rfl
    | some message => exact spoken_map speak choose change (next message) _
  | .coin type next, before => by
    simp only [Hearing.map, Hearing.spoken]
    exact spoken_map speak choose change (next _) _

/-- A list heard from a speaker that says the item at the length of the path so far: the
items from that length on. -/
theorem hearList_spoken {Plain CoinType : Type} {Coin : CoinType → Type} (items : List Plain)
    (choose : Path Plain CoinType Coin → (type : CoinType) → Coin type) :
    (count : Nat) → (before : Path Plain CoinType Coin) → before.length + count = items.length →
      (hearList count).spoken (fun path => items[path.length]?) choose before =
        some (items.drop before.length)
  | 0, before, total => by
    simp only [Nat.add_zero] at total
    simp [hearList_zero, Hearing.spoken, total]
  | count + 1, before, total => by
    have inside : before.length < items.length := by omega
    simp only [hearList_succ, Hearing.spoken, List.getElem?_eq_getElem inside]
    rw [spoken_map, hearList_spoken items choose count _ (by simp; omega), List.length_append,
      List.length_singleton, List.drop_eq_getElem_cons inside]
    rfl

/-- The hashes of vectors asked in turn, answered by one function. -/
theorem hashes_run (answers : QueryImpl HashSpec Id) :
    (vectors : List Vec) →
      (simulateQ answers (vectors.mapM hashOf)).run = vectors.map fun vector => answers vector
  | [] => rfl
  | vector :: rest => by
    have rest_run := hashes_run answers rest
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, hashOf, simulateQ_spec_query,
      List.map_cons] at rest_run ⊢
    rw [← rest_run]
    rfl

theorem zip_map_map {Item Left Right : Type} (left : Item → Left) (right : Item → Right) :
    (items : List Item) →
      (items.map left).zip (items.map right) = items.map fun item => (left item, right item)
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (zip_map_map left right rest)

/-- A lookup of the key of an item, among items each with its key and value, finds its value
where every item of that key has that value. -/
theorem lookup_functional {Item Key Value : Type} [DecidableEq Key] (key : Item → Key)
    (value : Item → Value) (item : Item) :
    (items : List Item) → item ∈ items → (∀ other ∈ items, key other = key item →
      value other = value item) →
      (items.map fun other => (key other, value other)).lookup (key item) = some (value item)
  | [], member, _ => absurd member List.not_mem_nil
  | first :: rest, member, functional => by
    by_cases same : key first = key item
    · simp [same, functional first List.mem_cons_self same]
    · have later : item ∈ rest := by
        rcases List.mem_cons.mp member with here | there
        · exact absurd (congrArg key here.symm) same
        · exact there
      simp only [List.map_cons, List.lookup]
      rw [show (key item == key first) = false from beq_false_of_ne (Ne.symm same)]
      exact lookup_functional key value item rest later fun other inside =>
        functional other (List.mem_cons_of_mem _ inside)

section Law

variable {CoinType : Type} {Coin : CoinType → Type}

/-- The commitment of the hash provider is the hash of the vector. -/
theorem hashProvider_commitOf (Label : Type) [DecidableEq Label] (answers : QueryImpl HashSpec Id)
    (entry : (_ : Label) × Vec) :
    (hashProvider Label (Coin := Coin)).commitOf answers entry = (answers entry.2, ()) := by
  simp [Provider.commitOf, hashProvider, hashOf]
  rfl

/-- The check of the hash provider, where each vector opened hashes to its commitment: the
table of the vectors opened at the handles. -/
theorem hashProvider_check (Label : Type) [DecidableEq Label] (answers : QueryImpl HashSpec Id)
    (handles : Handles Label fun _ => Digest) (opened : List Vec)
    (lengths : opened.length = handles.length)
    (hashed : opened.map (fun vector => answers vector) = handles.map (·.2)) :
    (simulateQ answers ((hashProvider Label (Coin := Coin)).check handles opened).run).run =
      some (tableOf Label handles opened) := by
  have asked : simulateQ answers (opened.mapM hashOf) =
      (pure (opened.map fun vector => answers vector) : Id (List Digest)) :=
    hashes_run answers opened
  simp only [hashProvider, lengths, ite_true, OptionT.run_bind, OptionT.run_lift, Option.elimM,
    bind_assoc, pure_bind, Option.elim, simulateQ_bind, asked, hashed]
  simp

/-- **The hash provider's prover passes its check.** The opening phase hears the payloads in
order; each hashes to its commitment; and the first payload opened at the handle of a query is
the payload of the query, as two payloads of one handle are one payload. -/
theorem hashProvider_opens (Label : Type) [DecidableEq Label] :
    (hashProvider Label (Coin := Coin)).Opens := by
  intro answers payloads most asked choose distinct _
  have committed : ((hashProvider Label (Coin := Coin)).commitAll answers payloads).map
      (fun entry => entry.2.2.1) = payloads.map (·.2) := by
    simp [Provider.commitAll, Function.comp_def]
  refine ⟨payloads.map (·.2), ?_, ?_⟩
  · change (hearList (payloads.map
      ((hashProvider Label (Coin := Coin)).handleOf answers)).length).spoken
      (fun path => (((hashProvider Label (Coin := Coin)).commitAll answers payloads).map
        fun entry => entry.2.2.1)[path.length]?) choose [] = _
    rw [committed, hearList_spoken (payloads.map (·.2)) choose _ [] (by simp)]
    rfl
  refine ⟨tableOf Label (payloads.map ((hashProvider Label (Coin := Coin)).handleOf answers))
      (payloads.map (·.2)),
    hashProvider_check Label answers _ _ (by simp)
      (by simp [Provider.handleOf, hashProvider_commitOf, Function.comp_def]), ?_⟩
  intro query _
  have functional : ∀ other ∈ payloads, (hashProvider Label (Coin := Coin)).handleOf answers other =
      (hashProvider Label (Coin := Coin)).handleOf answers (payloads.get query.1) →
        other.2 = (payloads.get query.1).2 := by
    intro other member same
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp member
    rw [distinct index query.1 same]
  simp only [tableOf, zip_map_map]
  rw [show (⟨(payloads.get query.1).1, ((hashProvider Label (Coin := Coin)).commitOf answers
      (payloads.get query.1)).1⟩ : (_ : Label) × Digest) =
      (hashProvider Label (Coin := Coin)).handleOf answers (payloads.get query.1) from rfl,
    lookup_functional ((hashProvider Label (Coin := Coin)).handleOf answers) (·.2) _ payloads
      (List.get_mem payloads query.1) functional]
  rfl

end Law

/-! ## One oracle message under the hash, with one query -/

/-- The digest of a vector: its bits as a number. -/
def pack (vector : Vec) : Digest :=
  ⟨(vector 0).toNat + 2 * (vector 1).toNat + 4 * (vector 2).toNat + 8 * (vector 3).toNat, by
    have := Bool.toNat_le (vector 0); have := Bool.toNat_le (vector 1)
    have := Bool.toNat_le (vector 2); have := Bool.toNat_le (vector 3); omega⟩

/-- The hash answered by the digest of a vector. -/
def packing : QueryImpl HashSpec Id := ⟨pack⟩

/-- A vector. -/
def sample : Vec := ![true, false, true, true]

/-- Another vector. -/
def other : Vec := ![true, true, true, true]

/-- One oracle message of four bits and a coin that names a position; the decision asks the
bit at the position and accepts where it is the claim. -/
def point (Plain : Type) : NamedInteraction Plain Unit Unit Positions (fun _ => Fin 4)
    (fun _ => Bool) Bool (Nat × Fin 4) Unit where
  hearing := fun _ => .hear fun
    | .oracle () name => .coin () fun position => .done (name, position)
    | .plain _ => .reject
  decision := fun claim view => do
    let bit ← OptionT.lift (liftM ((Queries Unit (Name Unit) (fun _ => Fin 4)
      fun _ => Bool).query ⟨(), view.1, view.2⟩))
    if bit = claim then pure () else failure

-- The compiled hearing: the commitment, the coin, and the opening phase of one vector.
example : (((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing false).advance
    [.heard (.oracle () (pack sample)), .coin () 1, .heard (.plain sample)] =
      some (.done ((((0, 1), [⟨(), pack sample⟩]), [sample]))) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, point, hashProvider]

-- The vector opened hashes to the commitment, and its bit at the coin is the claim: accepted.
example : (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered packing).accepts false
    ((((0, 1), [⟨(), pack sample⟩]), [sample])) () := rfl

-- Another vector opened does not hash to the commitment: rejected, whatever it reads.
example : ¬ (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered packing).accepts
    true ((((0, 1), [⟨(), pack sample⟩]), [other])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The bit at the coin is not the claim: rejected.
example : ¬ (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered packing).accepts
    true ((((0, 1), [⟨(), pack sample⟩]), [sample])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The law's hypothesis that distinct payloads have distinct handles is needed: where the
-- hash answers every vector alike, two payloads of one handle are answered from the first, and
-- a query of the second at a position where they differ is answered otherwise than it reads.
example : tableOf Unit [⟨(), 0⟩, ⟨(), 0⟩] [sample, other] () 0 1 = some (sample 1) ∧
    sample 1 ≠ other 1 := ⟨rfl, by decide⟩

/-! ## A provider whose opening phase is sized by the bound of each label -/

/-- A hash of a position and a bit. -/
abbrev PairHash : OracleSpec.{0, 0} (Fin 4 × Bool) := (Fin 4 × Bool) →ₒ Digest

/-- A commitment of the positions provider: a digest at each position. -/
abbrev Digests : Unit → Type := fun _ => Fin 4 → Digest

/-- Hearing lists of plain values of given lengths, in order. -/
def hearEach {Plain CoinType : Type} {Coin : CoinType → Type} (counts : List Nat) :
    Hearing Plain CoinType Coin (List (List Plain)) :=
  counts.foldr (fun count rest => (hearList count).bind fun first => rest.map (first :: ·))
    (.done [])

/-- The positions and bits opened at each commitment, as a table. -/
def pairTable (handles : Handles Unit Digests) (opened : List (List (Fin 4 × Bool))) :
    AnswerTable Unit Digests (fun _ => Fin 4) (fun _ => Bool) :=
  fun label digests position =>
    ((handles.zip opened).lookup ⟨label, digests⟩).bind fun pairs => pairs.lookup position

/-- The check of an opened position and bit against a commitment. -/
def checkPair (digests : Fin 4 → Digest) (pair : Fin 4 × Bool) :
    OptionT (OracleComp PairHash) Unit := do
    let digest ← OptionT.lift (liftM (PairHash.query pair))
    if digest = digests pair.1 then pure () else failure

/-- The digest of a position and a bit. -/
def hashPair (position : Fin 4) (bit : Bool) : OracleComp PairHash Digest :=
  liftM (PairHash.query (position, bit))

/-- A provider that opens positions: a commitment is a digest of each position with its bit,
and the opening phase hears, for each commitment, as many positions with their bits as the
bound of its label. Only those positions are answered; the decision's query at another is a
refusal. -/
def positionsProvider : Provider PairHash (Fin 4 × Bool) Unit Unit Positions (fun _ => Fin 4)
    (fun _ => Bool) Digests (fun _ => Vec) where
  Opened := List (List (Fin 4 × Bool))
  opening := fun handles most => hearEach (handles.map fun handle => most handle.1)
  check := fun handles opened =>
    if opened.length = handles.length then do
      (handles.zip opened).forM fun entry => entry.2.forM (checkPair entry.1.2)
      pure (pairTable handles opened)
    else failure
  read := fun _ vector position => vector position
  holding := fun _ => .binds
  Kept := fun _ => Unit
  commit := fun _ vector => do
    let first ← hashPair 0 (vector 0)
    let second ← hashPair 1 (vector 1)
    let third ← hashPair 2 (vector 2)
    let fourth ← hashPair 3 (vector 3)
    pure (![first, second, third, fourth], ())
  respond := fun committed most asked path =>
    let pairs := committed.flatMap fun entry =>
      ((asked.filterMap fun (query : (_ : Unit) × Digests () × Fin 4) =>
          if query.2.1 = entry.2.1 then some query.2.2 else none) ++
        List.replicate (most entry.1) 0).take (most entry.1) |>.map
          fun position => (position, entry.2.2.1 position)
    pairs[path.length]?

/-- The hash of a position and a bit: the position twice, and the bit. -/
def pairing : QueryImpl PairHash Id := ⟨fun pair => ⟨2 * pair.1.val + pair.2.toNat, by
  have := pair.1.isLt; have := Bool.toNat_le pair.2; omega⟩⟩

/-- The commitment of the positions provider to the sample, under `pairing`. -/
def sampleDigests : Fin 4 → Digest := ![1, 2, 5, 7]

example : (simulateQ pairing (positionsProvider.commit () sample)).run.1 = sampleDigests := by
  decide

-- At the bound of one query, the compiled hearing hears the commitment, the coin and one
-- position with its bit.
example : (((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).hearing false).advance
    [.heard (.oracle () sampleDigests), .coin () 1, .heard (.plain (1, false))]) =
      some (.done ((((0, 1), [⟨(), sampleDigests⟩]), [[(1, false)]]))) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, point, positionsProvider, hearEach]

-- At the bound of two queries, it hears two.
example : (((positionsProvider.compile (fun _ => 2) (point (Fin 4 × Bool))).hearing false).advance
    [.heard (.oracle () sampleDigests), .coin () 1, .heard (.plain (1, false)),
      .heard (.plain (3, true))]) =
      some (.done ((((0, 1), [⟨(), sampleDigests⟩]), [[(1, false), (3, true)]]))) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, point, positionsProvider, hearEach]

-- The position at the coin is opened and its bit is the claim: accepted.
example : ((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).answered
    pairing).accepts false ((((0, 1), [⟨(), sampleDigests⟩]), [[(1, false)]])) () := rfl

-- Another position is opened, with its true bit: the check passes, the table does not answer
-- the position at the coin, and the query there is a refusal.
example : ((simulateQ pairing (positionsProvider.check [⟨(), sampleDigests⟩]
    [[(2, true)]]).run).run.map fun table =>
      (table () sampleDigests 2, table () sampleDigests 1)) = some (some true, none) := by
  decide

example : ¬ ((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).answered
    pairing).accepts false ((((0, 1), [⟨(), sampleDigests⟩]), [[(2, true)]])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The bit opened at the coin is not the bit committed: the check fails.
example : ¬ ((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).answered
    pairing).accepts true ((((0, 1), [⟨(), sampleDigests⟩]), [[(1, true)]])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The honest prover opens the position that it recorded.
example : positionsProvider.respond [⟨(), sampleDigests, sample, ()⟩] (fun _ => 1)
    [⟨(), sampleDigests, 1⟩] [] = some (1, false) := by
  decide

-- Over the bound: two queries recorded at the bound of one. The honest prover opens the first
-- only, and the table that the check gives does not answer the second, so the decision would
-- refuse it: the law holds within the bound and not beyond it.
example : @Eq (Option (List (List (Fin 4 × Bool))))
    ((positionsProvider.opening [⟨(), sampleDigests⟩] (fun _ => 1)).spoken
      (positionsProvider.respond [⟨(), sampleDigests, sample, ()⟩] (fun _ => 1)
        [⟨(), sampleDigests, 1⟩, ⟨(), sampleDigests, 2⟩]) (fun _ _ => 0) [])
      (some [[(1, false)]]) := by
  decide

example : ((simulateQ pairing (positionsProvider.check [⟨(), sampleDigests⟩]
    [[(1, false)]]).run).run.map fun table => table () sampleDigests 2) = some none := by
  decide

/-! ## Two oracle messages, a folding, and queries at positions from coins -/

/-- The coins of the folding shape: a bit to fold with, then a position of the folded
vector. -/
abbrev FoldCoin : Bool → Type
  | false => Bool
  | true => Fin 2

/-- Two oracle messages of four bits with a bit said between them, and a position below two
said after them. The decision asks the first at the position and two after it, the second at
the position, and accepts where the second is the first folded with the bit: the bit at the
position, plus the bit two after it where the coin is one. -/
def folding : NamedInteraction Vec (Fin 2) Bool FoldCoin (fun _ => Fin 4) (fun _ => Bool) Unit
    (Nat × Bool × Nat × Fin 2) Unit where
  hearing := fun _ => .hear fun
    | .oracle label first => if label = 0 then .coin false fun bit => .hear fun
        | .oracle label second => if label = 1 then
            .coin true fun position => .done (first, bit, second, position) else .reject
        | .plain _ => .reject
      else .reject
    | .plain _ => .reject
  decision := fun _ view => do
    let ask := fun (label : Fin 2) (name : Nat) (position : Fin 4) => OptionT.lift (liftM
      ((Queries (Fin 2) (Name (Fin 2)) (fun _ => Fin 4) fun _ => Bool).query
        ⟨label, name, position⟩))
    let low ← ask 0 view.1 ⟨view.2.2.2.val, by omega⟩
    let high ← ask 0 view.1 ⟨view.2.2.2.val + 2, by omega⟩
    let folded ← ask 1 view.2.2.1 ⟨view.2.2.2.val, by omega⟩
    if folded = (low ^^ (view.2.1 && high)) then pure () else failure

/-- The sample folded with the bit one. -/
def folded : Vec := ![false, true, false, false]

-- The compiled hearing: two commitments with a bit between them, the position, and the
-- opening phase of two vectors.
example : (((hashProvider (Fin 2)).compile (fun _ => 2) folding).hearing ()).advance
    [.heard (.oracle 0 (pack sample)), .coin false true, .heard (.oracle 1 (pack folded)),
      .coin true 1, .heard (.plain sample), .heard (.plain folded)] =
      some (.done ((((0, true, 1, 1), [⟨0, pack sample⟩, ⟨1, pack folded⟩]),
        [sample, folded]))) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, folding, hashProvider]

-- The fold is honest at the position one: accepted.
example : (((hashProvider (Fin 2)).compile (fun _ => 2) folding).answered packing).accepts ()
    ((((0, true, 1, 1), [⟨0, pack sample⟩, ⟨1, pack folded⟩]), [sample, folded])) () := rfl

-- A second vector that is not the fold, at a position where it differs: rejected.
example : ¬ (((hashProvider (Fin 2)).compile (fun _ => 2) folding).answered packing).accepts ()
    ((((0, true, 1, 1), [⟨0, pack sample⟩, ⟨1, pack sample⟩]), [sample, sample])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

/-! ## Two kinds in one protocol -/

/-- A setup drawn once: a shift of digests. -/
abbrev SetupSpec : OracleSpec.{0, 0} Unit := Unit →ₒ Digest

/-- A commitment that binds only: the digest of a vector shifted by the setup. -/
def shiftProvider (Label : Type) [DecidableEq Label] {CoinType : Type} {Coin : CoinType → Type} :
    Provider SetupSpec Vec Label CoinType Coin (fun _ => Fin 4) (fun _ => Bool)
      (fun _ => Digest) (fun _ => Vec) where
  Opened := List Vec
  opening := fun handles _ => hearList handles.length
  check := fun handles opened =>
    if opened.length = handles.length then do
      let shift ← OptionT.lift (liftM (SetupSpec.query ()))
      if opened.map (fun vector => pack vector + shift) = handles.map (·.2) then
        pure (tableOf Label handles opened)
      else failure
    else failure
  read := fun _ vector position => vector position
  holding := fun _ => .binds
  Kept := fun _ => Unit
  commit := fun _ vector => do
    let shift ← liftM (SetupSpec.query ())
    pure (pack vector + shift, ())
  respond := fun committed _ _ path => (committed.map fun entry => entry.2.2.1)[path.length]?

/-- The hash provider and the shift provider, each lifted to the sum of their primitives, as
one provider. -/
def twoKinds : Provider (HashSpec + SetupSpec) Vec (Unit ⊕ Unit) Unit Positions
    (Sum.elim (fun _ => Fin 4) fun _ => Fin 4) (Sum.elim (fun _ => Bool) fun _ => Bool)
    (Sum.elim (fun _ => Digest) fun _ => Digest) (Sum.elim (fun _ => Vec) fun _ => Vec) :=
  Provider.sum ((hashProvider Unit).lift (HashSpec + SetupSpec) leftLog)
    ((shiftProvider Unit).lift (HashSpec + SetupSpec) rightLog)

-- The first kind extracts its payload and the second binds only.
example : ∃ extract, twoKinds.holding (.inl ()) = .extracts extract := ⟨_, rfl⟩
example : twoKinds.holding (.inr ()) = .binds := rfl

/-- An oracle message of each kind and a position; the decision asks both at the position and
accepts where they agree. -/
def agree : NamedInteraction Vec (Unit ⊕ Unit) Unit Positions
    (Sum.elim (fun _ => Fin 4) fun _ => Fin 4) (Sum.elim (fun _ => Bool) fun _ => Bool) Unit
    (Nat × Nat × Fin 4) Unit where
  hearing := fun _ => .hear fun
    | .oracle (.inl ()) first => .hear fun
        | .oracle (.inr ()) second => .coin () fun position => .done (first, second, position)
        | _ => .reject
    | _ => .reject
  decision := fun _ view => do
    let left : Bool ← OptionT.lift (liftM ((Queries (Unit ⊕ Unit) (Name (Unit ⊕ Unit))
      (Sum.elim (fun _ => Fin 4) fun _ => Fin 4) (Sum.elim (fun _ => Bool) fun _ => Bool)).query
        ⟨.inl (), view.1, view.2.2⟩))
    let right : Bool ← OptionT.lift (liftM ((Queries (Unit ⊕ Unit) (Name (Unit ⊕ Unit))
      (Sum.elim (fun _ => Fin 4) fun _ => Fin 4) (Sum.elim (fun _ => Bool) fun _ => Bool)).query
        ⟨.inr (), view.2.1, view.2.2⟩))
    if left = right then pure () else failure

/-- The hash and the setup answered: the digest of a vector, and the shift five. -/
def both : QueryImpl (HashSpec + SetupSpec) Id := ⟨fun
  | .inl vector => (pack vector : Digest)
  | .inr () => (5 : Digest)⟩

-- The compiled hearing: the two commitments, the position, then the opening phase of the first
-- kind and that of the second.
example : ((twoKinds.compile (fun _ => 1) agree).hearing ()).advance
    [.heard (.oracle (.inl ()) (pack sample)), .heard (.oracle (.inr ()) (pack sample + 5)),
      .coin () 2, .heard (.plain sample), .heard (.plain sample)] =
      some (.done ((((0, 1, 2), [⟨.inl (), pack sample⟩, ⟨.inr (), pack sample + 5⟩]),
        ([sample], [sample])))) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, agree, twoKinds, Provider.sum, Provider.lift, hashProvider, shiftProvider,
    leftEntries, rightEntries]

-- Both openings pass their checks and agree at the position: accepted.
example : ((twoKinds.compile (fun _ => 1) agree).answered both).accepts ()
    ((((0, 1, 2), [⟨.inl (), pack sample⟩, ⟨.inr (), pack sample + 5⟩]),
      ([sample], [sample]))) () := rfl

-- The second opening is not shifted by the setup: its check fails, and the sum rejects.
example : ¬ ((twoKinds.compile (fun _ => 1) agree).answered both).accepts ()
    ((((0, 1, 2), [⟨.inl (), pack sample⟩, ⟨.inr (), pack sample⟩]),
      ([sample], [sample]))) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The honest prover of the sum speaks as the first kind's prover and then as the second's.
example : twoKinds.respond [⟨.inl (), pack sample, sample, ()⟩,
    ⟨.inr (), pack other + 5, other, ()⟩] (fun _ => 1) [] [] = some sample := rfl
example : twoKinds.respond [⟨.inl (), pack sample, sample, ()⟩,
    ⟨.inr (), pack other + 5, other, ()⟩] (fun _ => 1) [] [.heard sample] = some other := rfl


/-! ## What breaks a provider -/

/-- A log in which the sample was hashed to its digest. -/
def sampleLog : QueryLog HashSpec := [⟨sample, pack sample⟩]

/-- The commitment to the sample, seen at that log. -/
def sampleSeen : Seen HashSpec Unit fun _ => Digest :=
  Seen.note [] sampleLog [⟨(), pack sample⟩]

-- A table that answers the commitment to the sample as another vector breaks the hash
-- provider: the payload extracted from the log is the sample, and the two differ at one.
example : (hashProvider Unit (Coin := Positions)).Broken [⟨(), pack sample⟩] sampleSeen
    [tableOf Unit [⟨(), pack sample⟩] [other]] :=
  Or.inl ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, _, rfl, 1, true, rfl,
    by decide⟩

-- The honest table does not.
example : ¬ (hashProvider Unit (Coin := Positions)).Broken [⟨(), pack sample⟩] sampleSeen
    [tableOf Unit [⟨(), pack sample⟩] [sample]] := by
  rintro (⟨answers, member, entry, inside, extract, holding, position, reply, answered, wrong⟩ |
    ⟨entry, _, binds, _⟩)
  · simp only [List.mem_singleton] at member inside
    subst member inside
    simp only [hashProvider, Holding.extracts.injEq] at holding
    subst holding
    revert position reply
    decide
  · simp [hashProvider] at binds

/-- The commitment to the sample under the shift provider, at the shift five. -/
def shiftedSample : Digest := pack sample + 5

-- Two accepted tables that answer the position one of a binding commitment differently break
-- the shift provider: no one payload agrees with both.
example : (shiftProvider Unit (Coin := Positions)).Broken [⟨(), shiftedSample⟩] []
    [tableOf Unit [⟨(), shiftedSample⟩] [sample], tableOf Unit [⟨(), shiftedSample⟩] [other]] := by
  refine Or.inr ⟨⟨(), shiftedSample⟩, List.mem_singleton_self _, rfl,
    ⟨_, List.mem_cons_self, 0, true, rfl⟩, fun payload => ?_⟩
  cases bit : payload 1
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), 1, true, rfl,
      by simp [shiftProvider, bit]⟩
  · exact ⟨_, List.mem_cons_self, 1, false, rfl, by simp [shiftProvider, bit]⟩

-- One accepted table does not: the vector it opens agrees with it.
example : ¬ (shiftProvider Unit (Coin := Positions)).Broken [⟨(), shiftedSample⟩] []
    [tableOf Unit [⟨(), shiftedSample⟩] [sample]] := by
  rintro (⟨_, _, _, _, _, holding, _⟩ | ⟨entry, inside, _, _, disagrees⟩)
  · simp [shiftProvider] at holding
  · simp only [List.mem_singleton] at inside
    subst inside
    obtain ⟨answers, member, position, reply, answered, wrong⟩ := disagrees sample
    simp only [List.mem_singleton] at member
    subst member
    revert position reply
    decide

/-! ## The deployed route at the hash provider -/

-- The deployed route of the point shape at the hash provider: from a transfer, the author's
-- evidence and the hash provider's theorem, a route from the non-interactive game to the
-- targets of the evidence and the problems of the theorem.
noncomputable example {τ Bytes : Type} [DecidableEq Bytes]
    (line : Line Bool (Heard Vec Unit fun _ => Digest) Bytes)
    (drawing : Drawing Unit Positions) (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ)
    (valid : Bool → Prop) {targets : List Game}
    (transfer : Route ((hashProvider Unit).nonInteractive (fun _ => 1) (point Vec) line drawing
        world start [] valid)
      [(hashProvider Unit).ideal (point Vec) drawing valid,
        (hashProvider Unit).game Unit (fun _ => 1) 1 2 drawing world start []])
    (evidence : Route ((hashProvider Unit).ideal (point Vec) drawing valid) targets)
    (theorem_ : ProviderTheorem (hashProvider Unit) Unit (fun _ => 1) 1 2 drawing world start []) :
    Route ((hashProvider Unit).nonInteractive (fun _ => 1) (point Vec) line drawing world start []
      valid) (targets ++ theorem_.problems) :=
  (hashProvider Unit).deployed (fun _ => 1) (point Vec) line drawing world start [] valid Unit 1 2
    transfer evidence theorem_

end

end DemonstrandumTests.Theory.Provider
