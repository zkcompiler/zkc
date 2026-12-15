module

public import Demonstrandum.Theory.Interaction.Reads
public import Demonstrandum.Theory.Line.Route
public import Demonstrandum.Theory.Route.Carried
public import Demonstrandum.Theory.Route.Keys
import Demonstrandum.Theory.Commitment.Replay

/-!
# A hearing of wire messages read by position

A verifier in code hears wire messages, the chunks of a line, where the theory's interaction
hears messages: plain values and commitments. Where the code's hearing is the theory's read node
by node (`Hearing.Reads`), and the reader of each node that hears is fixed by the claim and the
wire messages heard before it, not by the coins (`Hearing.Reads.Positional`), a list of wire
messages is read place by place as a list of messages (`translateAt`), with no coin. Where the
reader of each place is also one to one, two lists of wire messages that read alike are one list
(`translateAt_injective`): such a reading is a `PositionalReading`. A reader of each place gives
one: the hearing read through it, a rejection where it reads nothing (`Hearing.through`), reads
by position wherever the reader of each place is one to one (`PositionalReading.ofReader`). A
hearing reads itself so, each message as itself (`PositionalReading.self`).

**State restoration is carried along such a reading** (`PositionalReading.restoration_le`). A
player of state restoration of the hearing of wire messages is carried onto a player of state
restoration of the hearing of messages: the built player asks the cell of the claim and the
messages that a key of a claim and wire messages reads as, which asks nothing of the reader,
and answers a key that reads as none from a table of its own, by draws of its own; it gives the
messages that the wire messages it gives read as. It asks no more cells than the given one, and
wins as often where what it gives reads: the two replays draw each block from the same cell and
reach the same transcript (`replay_positional`). Where what it gives does not read, the replay
of wire messages reaches no transcript (`replay_untranslated`), so the given player loses and
the built one loses nothing. The verdict reads the transcript and not the path, and the other
oracles' state takes note of a key at the key that it reads as. With the route of a line,
generic in the hearing, this is the route from the non-interactive game of a hearing of wire
messages at a line of wire messages to state restoration of the hearing that it reads.

The carrying of a play whose referee wins at most as often under the carried state
(`advantage_translated_map_le`) and a handler of a partial map of keys of a table with the
merge of its tables (`keyHandler`, `keyMerge`) are general (`Demonstrandum.Theory.Route.Keys`).

**The total form is not an instance.** The route of the trivial provider carries the committed
game onto the ideal game through a map of messages that is total (`Hearing.Along`): every
message has an image, the hearing of images need not refuse what is no image, and the transcript
is carried by a map. A positional reading goes the other way, from wire messages to messages,
is partial, refuses where it reads nothing, and keeps the transcript; so neither is an instance
of the other, and the route of the trivial provider stays as it is.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript : Type}

@[expose] public section

/-- **A node reads as its place.** At a node that hears after the other values `place`, each
other value reads as the reader at that place reads it, or the node reads nothing and the value
that the place reads is a rejection of the process of values. Coins keep the place, so the
reader of a node is fixed by the other values heard before it. -/
def Hearing.Reads.Positional (readAt : List Other → Other → Option Message) :
    {other : Hearing Other CoinType Coin Transcript} →
      {hearing : Hearing Message CoinType Coin Transcript} → Hearing.Reads other hearing →
        List Other → Prop
  | _, _, .done _, _ => True
  | _, _, .reject, _ => True
  | _, .hear next, .hear read reads _, place =>
    (∀ said, read said = readAt place said ∨
      (read said = none ∧ ∀ message, readAt place said = some message → next message = .reject)) ∧
    ∀ said message found, (reads said message found).Positional readAt (place ++ [said])
  | _, _, .coin reads, place => ∀ value, (reads value).Positional readAt place

/-- Other values read place by place, each at the other values before it: none where one does
not read. -/
def translateAt (readAt : List Other → Other → Option Message) (place : List Other) :
    List Other → Option (List Message)
  | [] => some []
  | said :: rest => (readAt place said).bind fun message =>
    (translateAt readAt (place ++ [said]) rest).map (message :: ·)

/-- **A hearing of wire messages that reads a hearing by position, one to one.** At every
claim, the hearing of wire messages is the hearing read node by node, each node at the reader of
its place, the claim and the wire messages heard before it; and at each place two wire messages
that read as one message are one. -/
structure PositionalReading {Claim Wire : Type}
    (other : Claim → Hearing Wire CoinType Coin Transcript)
    (hearing : Claim → Hearing Message CoinType Coin Transcript) where
  /-- The reader of each place. -/
  readAt : Claim → List Wire → Wire → Option Message
  /-- The hearing of wire messages is the hearing read node by node. -/
  reads : ∀ claim, Hearing.Reads (other claim) (hearing claim)
  /-- Each node reads at its place. -/
  positional : ∀ claim, (reads claim).Positional (readAt claim) []
  /-- Each place reads one to one. -/
  oneToOne : ∀ claim place (said said' : Wire) message, readAt claim place said = some message →
    readAt claim place said' = some message → said = said'

/-- A reading by position at claims read through a map: each claim reads as the claim that it
reads as. -/
def PositionalReading.comap {Claim Wire Tagged : Type}
    {other : Claim → Hearing Wire CoinType Coin Transcript}
    {hearing : Claim → Hearing Message CoinType Coin Transcript}
    (change : Tagged → Claim) (reading : PositionalReading other hearing) :
    PositionalReading (fun tagged => other (change tagged))
      (fun tagged => hearing (change tagged)) where
  readAt tagged := reading.readAt (change tagged)
  reads tagged := reading.reads (change tagged)
  positional tagged := reading.positional (change tagged)
  oneToOne tagged := reading.oneToOne (change tagged)

/-- The key of a claim and wire messages, as the key of the claim and the messages that the wire
messages read as. -/
def PositionalReading.translate {Claim Wire : Type}
    {other : Claim → Hearing Wire CoinType Coin Transcript}
    {hearing : Claim → Hearing Message CoinType Coin Transcript}
    (reading : PositionalReading other hearing) (key : Claim × List Wire) :
    Option (Claim × List Message) :=
  (translateAt (reading.readAt key.1) [] key.2).map fun heard => (key.1, heard)

end

/-! ## Reading place by place -/

public section

variable (readAt : List Other → Other → Option Message)

/-- What a list reads as, place by place, begins with what each of its prefixes reads as. -/
theorem translateAt_take : (place said : List Other) → (heard : List Message) →
    translateAt readAt place said = some heard → (count : Nat) →
      translateAt readAt place (said.take count) = some (heard.take count)
  | _, [], heard, translated, count => by
    simp only [translateAt, Option.some.injEq] at translated
    subst translated
    simp [translateAt]
  | place, said :: rest, heard, translated, count => by
    simp only [translateAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at translated
    obtain ⟨message, found, tail, translatedRest, rfl⟩ := translated
    cases count with
    | zero => simp [translateAt]
    | succ count =>
      simp only [List.take_succ_cons, translateAt, found, Option.bind_some,
        translateAt_take (place ++ [said]) rest tail translatedRest count, Option.map_some]

/-- Where each place reads one to one, two lists that read as one list are one list. -/
theorem translateAt_injective
    (oneToOne : ∀ place (said said' : Other) message, readAt place said = some message →
      readAt place said' = some message → said = said') :
    (place said said' : List Other) → (heard : List Message) →
      translateAt readAt place said = some heard → translateAt readAt place said' = some heard →
        said = said'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, heard, translated, translated' => by
    simp only [translateAt, Option.some.injEq] at translated
    subst translated
    simp [translateAt, Option.bind_eq_some_iff] at translated'
  | _, _ :: _, [], heard, translated, translated' => by
    simp only [translateAt, Option.some.injEq] at translated'
    subst translated'
    simp [translateAt, Option.bind_eq_some_iff] at translated
  | place, said :: rest, said' :: rest', heard, translated, translated' => by
    simp only [translateAt, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at translated translated'
    obtain ⟨message, found, tail, translatedRest, rfl⟩ := translated
    obtain ⟨message', found', tail', translatedRest', same⟩ := translated'
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    obtain rfl := oneToOne place said said' message' found found'
    rw [translateAt_injective oneToOne (place ++ [said]) rest rest' tail' translatedRest
      translatedRest']

/-- A list does not read where its head does not read at the place. -/
theorem translateAt_cons_none {place : List Other} {said : Other} (rest : List Other)
    (unread : readAt place said = none) : translateAt readAt place (said :: rest) = none := by
  simp [translateAt, unread]

end

/-! ## The replays of a hearing and of its reading -/

public section

variable {Seed : Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
  (readAt : List Other → Other → Option Message)

/-- The coins of a block, drawn from one seed, are drawn alike on both sides: both draws fail,
or both give a process after the block, the one read node by node as the other, each node at
its place. -/
theorem blockFrom_positional :
    {other : Hearing Other CoinType Coin Transcript} →
      {hearing : Hearing Message CoinType Coin Transcript} →
      (reads : Hearing.Reads other hearing) → (place : List Other) →
      reads.Positional readAt place → (start : Nat) → (seed : Seed) →
      (Hearing.blockFrom draw start other seed = none ∧
          Hearing.blockFrom draw start hearing seed = none) ∨
        ∃ (pathOther : Path Other CoinType Coin) (after : Hearing Other CoinType Coin Transcript)
          (path : Path Message CoinType Coin) (next : Hearing Message CoinType Coin Transcript)
          (related : Hearing.Reads after next),
          Hearing.blockFrom draw start other seed = some (pathOther, after) ∧
            Hearing.blockFrom draw start hearing seed = some (path, next) ∧
            related.Positional readAt place
  | _, _, .done transcript, _, positional, _, _ =>
    .inr ⟨[], _, [], _, .done transcript, rfl, rfl, positional⟩
  | _, _, .reject, _, positional, _, _ => .inr ⟨[], _, [], _, .reject, rfl, rfl, positional⟩
  | _, _, .hear read reads refuses, _, positional, _, _ =>
    .inr ⟨[], _, [], _, .hear read reads refuses, rfl, rfl, positional⟩
  | _, _, .coin (type := type) reads, place, positional, start, seed => by
    simp only [Hearing.blockFrom]
    cases draw start type seed with
    | none => exact .inl ⟨rfl, rfl⟩
    | some value =>
      simp only
      rcases blockFrom_positional (reads value) place (positional value) (start + 1) seed with
        ⟨none₁, none₂⟩ | ⟨pathOther, after, path, next, related, found₁, found₂, held⟩
      · rw [none₁, none₂]
        exact .inl ⟨rfl, rfl⟩
      · rw [found₁, found₂]
        exact .inr ⟨_, after, _, next, related, rfl, rfl, held⟩

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Where the processes stand after a block, the two settle alike. -/
theorem settle_positional (cellOther : List Other → m Seed) (cell : List Message → m Seed)
    {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing)
    (place : List Other) (positional : reads.Positional readAt place) (beforeOther : List Other)
    (before : List Message) (cells : cellOther beforeOther = cell before)
    {β : Type} (continueOther : Option (Path Other CoinType Coin ×
      Hearing Other CoinType Coin Transcript) → m β)
    (continueWith : Option (Path Message CoinType Coin × Hearing Message CoinType Coin Transcript) →
      m β)
    (alike : ∀ (pathOther : Path Other CoinType Coin)
      (after : Hearing Other CoinType Coin Transcript) (path : Path Message CoinType Coin)
      (next : Hearing Message CoinType Coin Transcript) (related : Hearing.Reads after next),
      related.Positional readAt place →
        continueOther (some (pathOther, after)) = continueWith (some (path, next)))
    (failing : continueOther none = continueWith none) :
    settle draw cellOther other beforeOther >>= continueOther =
      settle draw cell hearing before >>= continueWith := by
  cases reads with
  | done transcript =>
    simp only [settle, pure_bind]
    exact alike [] _ [] _ (.done transcript) positional
  | reject =>
    simp only [settle, pure_bind]
    exact alike [] _ [] _ .reject positional
  | hear read reads refuses =>
    simp only [settle, pure_bind]
    exact alike [] _ [] _ (.hear read reads refuses) positional
  | coin reads =>
    simp only [settle, bind_map_left, cells]
    refine bind_congr fun seed => ?_
    rcases blockFrom_positional draw readAt (.coin reads) place positional 0 seed with
      ⟨none₁, none₂⟩ | ⟨pathOther, after, path, next, related, found₁, found₂, held⟩
    · rw [none₁, none₂]
      exact failing
    · rw [found₁, found₂]
      exact alike _ _ _ _ related held

/-- **Two hearings read node by node, each node at its place, replay alike.** Where the other
values read place by place as the values, and the cells agree at what was heard before each
block, the replays give the same transcript, or both none. -/
theorem replay_positional (cellOther : List Other → m Seed) (cell : List Message → m Seed) :
    (said : List Other) → {other : Hearing Other CoinType Coin Transcript} →
      {hearing : Hearing Message CoinType Coin Transcript} →
      (reads : Hearing.Reads other hearing) → (place : List Other) →
      reads.Positional readAt place → (beforeOther : List Other) → (before : List Message) →
      (heard : List Message) → translateAt readAt place said = some heard →
      (∀ count, cellOther (beforeOther ++ said.take count) = cell (before ++ heard.take count)) →
      (Option.map Prod.snd) <$> replay draw cellOther other beforeOther said =
        (Option.map Prod.snd) <$> replay draw cell hearing before heard
  | [], _, _, reads, place, positional, beforeOther, before, heard, translated, cells => by
    simp only [translateAt, Option.some.injEq] at translated
    subst translated
    simp only [replay, map_bind]
    refine settle_positional draw readAt cellOther cell reads place positional beforeOther before
      (by simpa using cells 0) _ _ (fun pathOther after path next related _ => ?_) (by simp)
    cases related <;> simp
  | said :: rest, _, _, reads, place, positional, beforeOther, before, heard, translated,
      cells => by
    simp only [translateAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at translated
    obtain ⟨message, found, tail, translatedRest, rfl⟩ := translated
    simp only [replay, map_bind]
    refine settle_positional draw readAt cellOther cell reads place positional beforeOther before
      (by simpa using cells 0) _ _ (fun pathOther after path next related held => ?_) (by simp)
    cases related with
    | done _ | reject | coin _ => simp
    | hear read reads refuses =>
      simp only [map_bind, map_pure, Option.map_map]
      rcases held.1 said with same | ⟨refused, rejects⟩
      · rw [found] at same
        have step := replay_positional cellOther cell rest (reads said message same)
          (place ++ [said])
          (held.2 said message same) (beforeOther ++ [said]) (before ++ [message]) tail
          translatedRest fun count => by
            simpa [List.append_assoc] using cells (count + 1)
        simp only [map_eq_bind_pure_comp, Function.comp_def] at step
        exact step
      · have rejected := rejects message found
        rw [refuses said refused, rejected]
        cases rest <;> cases tail <;> simp [replay, settle]

/-- Where the processes stand after a block, a continuation that agrees on every process read
node by node at the place agrees after settling. -/
theorem settle_positional_self (cell : List Other → m Seed)
    {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing)
    (place : List Other) (positional : reads.Positional readAt place) (before : List Other)
    {β : Type} (first second : Option (Path Other CoinType Coin ×
      Hearing Other CoinType Coin Transcript) → m β)
    (alike : ∀ (path : Path Other CoinType Coin) (after : Hearing Other CoinType Coin Transcript)
      (next : Hearing Message CoinType Coin Transcript) (related : Hearing.Reads after next),
      related.Positional readAt place → first (some (path, after)) = second (some (path, after)))
    (failing : first none = second none) :
    settle draw cell other before >>= first = settle draw cell other before >>= second := by
  cases reads with
  | done transcript =>
    simp only [settle, pure_bind]
    exact alike [] _ _ (.done transcript) positional
  | reject =>
    simp only [settle, pure_bind]
    exact alike [] _ _ .reject positional
  | hear read reads refuses =>
    simp only [settle, pure_bind]
    exact alike [] _ _ (.hear read reads refuses) positional
  | coin reads =>
    simp only [settle, bind_map_left]
    refine bind_congr fun seed => ?_
    rcases blockFrom_positional draw readAt (.coin reads) place positional 0 seed with
      ⟨none₁, -⟩ | ⟨pathOther, after, path, next, related, found₁, -, held⟩
    · rw [none₁]
      exact failing
    · rw [found₁]
      exact alike _ _ _ related held

/-- **What does not read replays to nothing.** Where the other values do not read place by
place, the replay of the process of other values reaches no transcript: what follows it is what
follows none. -/
theorem replay_untranslated (cell : List Other → m Seed) :
    (said : List Other) → {other : Hearing Other CoinType Coin Transcript} →
      {hearing : Hearing Message CoinType Coin Transcript} →
      (reads : Hearing.Reads other hearing) → (place : List Other) →
      reads.Positional readAt place → (before : List Other) →
      translateAt readAt place said = none → {β : Type} →
      (continueWith : Option (Path Other CoinType Coin × Transcript) → m β) →
      replay draw cell other before said >>= continueWith =
        replay draw cell other before said >>= fun _ => continueWith none
  | [], _, _, _, _, _, _, unread, _, _ => by simp [translateAt] at unread
  | said :: rest, _, _, reads, place, positional, before, unread, _, continueWith => by
    simp only [replay, bind_assoc]
    refine settle_positional_self draw readAt cell reads place positional before _ _
      (fun path after next related held => ?_) (by simp)
    cases related with
    | done _ | reject | coin _ => simp
    | hear read reads refuses =>
      simp only [bind_assoc, pure_bind]
      have refusedOrRest : read said = none ∨ ∃ message, read said = some message ∧
          translateAt readAt (place ++ [said]) rest = none := by
        rcases held.1 said with same | ⟨refused, -⟩
        · cases found : read said with
          | none => exact .inl rfl
          | some message =>
            refine .inr ⟨message, rfl, ?_⟩
            rw [found] at same
            simpa [translateAt, ← same] using unread
        · exact .inl refused
      rcases refusedOrRest with refused | ⟨message, found, unreadRest⟩
      · rw [refuses said refused, replay_reject]
        simp
      · exact replay_untranslated cell rest (reads said message found) (place ++ [said])
          (held.2 said message found) (before ++ [said]) unreadRest _

end

/-! ## State restoration carried along a positional reading -/

section Restoration

variable {Claim Wire Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type}
  {other : Claim → Hearing Wire CoinType Coin Transcript}
  {hearing : Claim → Hearing Message CoinType Coin Transcript}

@[expose] public section

/-- What a player of the hearing of wire messages gives, as what a player of the hearing gives:
the claim, the messages that the wire messages read as (none where they do not read), and the
answer. -/
def PositionalReading.output {Answer : Type} (reading : PositionalReading other hearing)
    (submitted : Claim × List Wire × Answer) : Claim × List Message × Answer :=
  (submitted.1, (translateAt (reading.readAt submitted.1) [] submitted.2.1).getD [],
    submitted.2.2)

/-- The notes of state restoration of the hearing of wire messages: at a key, the note at the
key that it reads as, and none at a key that does not read. -/
def PositionalReading.notes {σ : Type} (reading : PositionalReading other hearing)
    (noted : Claim × List Message → σ → σ) : Claim × List Wire → σ → σ :=
  keyNotes reading.translate noted

/-- **The built player of state restoration of the hearing**: the given player with each key
asked at the key that it reads as, and a key that does not read answered from a table of its
own; it gives what the given player gives, read. -/
def PositionalReading.toRead [DecidableEq Claim] [DecidableEq Wire] {Seed Answer κ : Type}
    [SampleableType Seed] {rest : OracleSpec.{0, 0} κ} (reading : PositionalReading other hearing)
    (player : Unit → OracleComp ((unifSpec + rest) + Cells Claim Wire Seed)
      (Claim × List Wire × Answer)) :
    Unit → OracleComp ((unifSpec + rest) + Cells Claim Message Seed)
      (Claim × List Message × Answer) :=
  fun input => reading.output <$> translated (keyHandler reading.translate) ∅ player input

/-- The cell of a key of wire messages in the world of both tables: at a key that reads, the
cell of what it reads as; elsewhere the own table's cell. -/
def PositionalReading.bothCell [DecidableEq Claim] [DecidableEq Wire] [DecidableEq Message]
    {Seed σ : Type} [SampleableType Seed] (reading : PositionalReading other hearing)
    (claim : Claim) (before : List Wire) :
    StateT ((σ × (Cells Claim Message Seed).QueryCache) × (Cells Claim Wire Seed).QueryCache)
      ProbComp Seed :=
  StateT.mk fun state =>
    match reading.translate (claim, before) with
    | some key => (fun drawn => (drawn.1, ((state.1.1, drawn.2), state.2))) <$>
        ((Cells Claim Message Seed).randomOracle key).run state.1.2
    | none => (fun drawn => (drawn.1, (state.1, drawn.2))) <$>
        ((Cells Claim Wire Seed).randomOracle (claim, before)).run state.2

/-- The cell of a key of messages in the world of both tables. -/
def cellOfBoth [DecidableEq Claim] [DecidableEq Message] {Seed σ Wire : Type}
    [SampleableType Seed] (claim : Claim) (before : List Message) :
    StateT ((σ × (Cells Claim Message Seed).QueryCache) × (Cells Claim Wire Seed).QueryCache)
      ProbComp Seed :=
  StateT.mk fun state => (fun drawn => (drawn.1, ((state.1.1, drawn.2), state.2))) <$>
    ((Cells Claim Message Seed).randomOracle (claim, before)).run state.1.2

end

public section

/-- A positional reading reads keys one to one. -/
theorem PositionalReading.translate_apart (reading : PositionalReading other hearing)
    (key key' : Claim × List Wire) (read : Claim × List Message)
    (found : reading.translate key = some read) (found' : reading.translate key' = some read) :
    key = key' := by
  obtain ⟨claim, said⟩ := key
  obtain ⟨claim', said'⟩ := key'
  simp only [PositionalReading.translate, Option.map_eq_some_iff] at found found'
  obtain ⟨heard, translated, rfl⟩ := found
  obtain ⟨heard', translated', same⟩ := found'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rw [translateAt_injective (reading.readAt claim') (reading.oneToOne claim') [] said said' heard'
    translated translated']

/-- Where the other oracles' state takes note of no key, neither does it at the keys of wire
messages. -/
theorem PositionalReading.notes_none {σ : Type} (reading : PositionalReading other hearing)
    (key : Claim × List Wire) (state : σ) :
    state = reading.notes (fun _ state => state) key state := by
  simp only [PositionalReading.notes, keyNotes]
  split <;> rfl

variable [DecidableEq Claim] [DecidableEq Wire] [DecidableEq Message] {Seed σ κ : Type}
  [SampleableType Seed] {others : OracleSpec.{0, 0} κ}

/-- **The replays of a positional reading at a merged table.** Where the wire messages read as
the messages, the replay of the hearing of wire messages at the cells of the merged table and the
replay of the hearing at the cells of the table of messages give the same transcript, or both
none, and leave the other oracles' state alike. -/
theorem PositionalReading.replay_run (reading : PositionalReading other hearing)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (world : QueryImpl others (StateT σ ProbComp)) (claim : Claim) (said : List Wire)
    (heard : List Message) (translated : translateAt (reading.readAt claim) [] said = some heard)
    (state : σ) (cells : (Cells Claim Message Seed).QueryCache)
    (own : (Cells Claim Wire Seed).QueryCache) :
    (fun found => (found.1.map Prod.snd, found.2.1)) <$>
        (replay draw (fun before => tableWorld (K := Claim × List Wire) world
          (fun _ state => state) (.inr (claim, before))) (other claim) [] said).run
          (state, keyMerge reading.translate cells own) =
      (fun found => (found.1.map Prod.snd, found.2.1)) <$>
        (replay draw (fun before => tableWorld (K := Claim × List Message) world
          (fun _ state => state) (.inr (claim, before))) (hearing claim) [] heard).run
          (state, cells) := by
  have source : (replay draw (fun before => tableWorld (K := Claim × List Wire) world
        (fun _ state => state) (.inr (claim, before))) (other claim) [] said).run
        (state, keyMerge reading.translate cells own) =
      Prod.map id (fun both => (both.1.1, keyMerge reading.translate both.1.2 both.2)) <$>
        (replay draw (reading.bothCell claim) (other claim) [] said).run ((state, cells), own) := by
    rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := reading.bothCell claim),
      map_run_simulateQ_eq_of_query_map_eq]
    rintro before ⟨⟨state, cells⟩, own⟩
    change Prod.map id _ <$> (reading.bothCell (σ := σ) claim before).run ((state, cells), own) =
      (tableWorld (K := Claim × List Wire) world (fun _ state => state)
        (.inr (claim, before))).run (state, keyMerge reading.translate cells own)
    rw [tableWorld_run_inr]
    cases reads : reading.translate (claim, before) with
    | some key =>
      simp only [PositionalReading.bothCell, StateT.run_mk, reads, Functor.map_map]
      rw [← randomOracle_run_map (fun cells => keyMerge reading.translate cells own) key
        (claim, before) (fun cells => keyMerge_apply_of_read _ _ _ reads)
        (fun cells seed => keyMerge_cacheQuery_cells _ reading.translate_apart _ _ reads seed),
        Functor.map_map]
      rfl
    | none =>
      simp only [PositionalReading.bothCell, StateT.run_mk, reads, Functor.map_map]
      rw [← randomOracle_run_map (fun own => keyMerge reading.translate cells own) (claim, before)
        (claim, before) (fun own => keyMerge_apply_of_read_none _ _ _ reads)
        (fun own seed => keyMerge_cacheQuery_own _ _ _ reads seed), Functor.map_map]
      rfl
  have target : Prod.map id (fun both => both.1) <$>
        (replay draw (cellOfBoth (Wire := Wire) claim) (hearing claim) [] heard).run
          ((state, cells), own) =
      (replay draw (fun before => tableWorld (K := Claim × List Message) world
        (fun _ state => state) (.inr (claim, before))) (hearing claim) [] heard).run
        (state, cells) := by
    rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := fun before =>
      tableWorld (K := Claim × List Message) world (fun _ state => state) (.inr (claim, before))),
      map_run_simulateQ_eq_of_query_map_eq]
    rintro before ⟨⟨state, cells⟩, own⟩
    change Prod.map id _ <$> (cellOfBoth (σ := σ) (Wire := Wire) claim before).run
      ((state, cells), own) = (tableWorld (K := Claim × List Message) world (fun _ state => state)
        (.inr (claim, before))).run (state, cells)
    rw [tableWorld_run_inr]
    simp only [cellOfBoth, StateT.run_mk, Functor.map_map]
    rfl
  have middle := replay_positional draw (reading.readAt claim) (reading.bothCell (σ := σ) claim)
    (cellOfBoth (Wire := Wire) claim) said (reading.reads claim) [] (reading.positional claim) []
    [] heard translated fun count => by
      have reads : reading.translate (claim, said.take count) = some (claim, heard.take count) := by
        simp [PositionalReading.translate,
          translateAt_take (reading.readAt claim) [] said heard translated count]
      simp only [List.nil_append]
      unfold PositionalReading.bothCell cellOfBoth
      rw [reads]
  have carried := congrArg (fun computation =>
    (fun found => (found.1, found.2.1.1)) <$> computation.run ((state, cells), own)) middle
  simp only [StateT.run_map, Functor.map_map] at carried
  rw [source, ← target]
  simp only [Functor.map_map]
  exact carried

end

public section

variable [DecidableEq Claim] [DecidableEq Wire] [DecidableEq Message]
  [∀ type, SampleableType (Coin type)] {σ κ Answer : Type}

/-- **State restoration carried along a positional reading.** The built player keeps to the
budget of the given one, and wins state restoration of the hearing at least as often as the
given one wins state restoration of the hearing of wire messages, where the verdict reads the
transcript and not the path, and the other oracles' state takes note of a key at the key that it
reads as. -/
theorem PositionalReading.restoration_le (reading : PositionalReading other hearing)
    (drawing : Drawing CoinType Coin) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (pathFree : ∀ left claim path transcript answer,
      won left claim path transcript answer = won left claim [] transcript answer)
    (noted : Claim × List Message → σ → σ) (notedWire : Claim × List Wire → σ → σ)
    (notes : ∀ key state, notedWire key state = reading.notes noted key state) :
    let wired := stateRestoration drawing other (unifSpec + rest) (drawsAnd world) initial
      (beside classes) (fun left claim _ transcript answer => won left claim [] transcript answer)
      notedWire
    let restored := stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
      (beside classes) won noted
    (∀ budget player, wired.within budget player →
      restored.within budget (reading.toRead player)) ∧
    ∀ budget player, wired.within budget player →
      wired.advantage player ≤ restored.advantage (reading.toRead player) := by
  obtain rfl : notedWire = reading.notes noted := funext fun key => funext (notes key)
  dsimp only
  refine ⟨fun budget player held => ?_, fun budget player _ => ?_⟩
  · refine within_translated_map (keyHandler reading.translate) ∅ _ _ _ _ _ _ _ _ 0 0 _ _
      budget budget ?_ reading.output player held
    intro entry member
    rcases List.mem_cons.1 member with rfl | member
    · refine ⟨(cells, Sum.isRight), List.mem_cons_self, le_rfl, fun asked own => ?_⟩
      refine keyHandler_isQueryBoundP reading.translate _ _ ?_ ?_ ?_ asked own
      · intro bound
        rfl
      · intro asked counts
        simp at counts
      · intro _ _ _ _
        rfl
    · obtain ⟨named, namedMember, rfl⟩ := List.mem_map.1 member
      refine ⟨(named.1, Sum.elim named.2 fun _ => false),
        List.mem_cons_of_mem _ (List.mem_map_of_mem namedMember), le_rfl, fun asked own => ?_⟩
      obtain ⟨original, -, rfl⟩ := List.mem_map.1 namedMember
      refine keyHandler_isQueryBoundP reading.translate _ _ ?_ ?_ ?_ asked own
      · intro bound
        rfl
      · intro asked counts
        exact counts
      · intro _ _ _ counts
        simp at counts
  · refine advantage_translated_map_le (keyHandler reading.translate) ∅ _ _ _ _ _ _ _ _
      reading.output 0 _ _
      (fun restored => (restored.2.1, keyMerge reading.translate restored.2.2 restored.1))
      ?_ ?_ ?_ player
    · change Prod.map id _ <$> (pure (((), ()), (initial, ∅)) : ProbComp _) =
        pure (((), ()), (initial, ∅))
      simp [keyMerge_empty]
    · rintro asked own ⟨state, cells⟩
      exact run_keyHandler_keyMerge reading.translate reading.translate_apart world noted asked
        own state cells
    · rintro - ⟨claim, said, answer⟩ own ⟨state, cells⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind, map_bind, id]
      cases translatedSaid : translateAt (reading.readAt claim) [] said with
      | none =>
        have untranslated := replay_untranslated drawing.draw (reading.readAt claim)
          (fun before => (tableWorld (K := Claim × List Wire) (drawsAnd world)
            fun _ state => state) (.inr (claim, before)))
          said (reading.reads claim) [] (reading.positional claim) [] translatedSaid
          (fun found => (pure found : StateT _ ProbComp _))
        simp only [bind_pure] at untranslated
        rw [untranslated]
        simp
      | some heard =>
        refine le_of_eq ?_
        simp only [PositionalReading.output, translatedSaid, Option.getD_some]
        let finishWith : Option Transcript × σ → ProbComp Prop := fun found =>
          match found.1 with
          | none => pure False
          | some transcript => (fun won => won = true) <$>
              (Prod.fst <$> (won state claim [] transcript answer).run found.2)
        calc _ = prEvent (((fun found => (found.1.map Prod.snd, found.2.1)) <$>
              (replay drawing.draw (fun before => tableWorld (K := Claim × List Wire)
                (drawsAnd world) (fun _ state => state) (.inr (claim, before))) (other claim) []
                said).run (state, keyMerge reading.translate cells own)) >>= finishWith) := by
              congr 1
              rw [bind_map_left]
              refine bind_congr fun found => ?_
              rcases found with ⟨_ | ⟨path, transcript⟩, state', table'⟩
              · simp
              · simp [StateT.run_mk]
          _ = prEvent (((fun found => (found.1.map Prod.snd, found.2.1)) <$>
              (replay drawing.draw (fun before => tableWorld (K := Claim × List Message)
                (drawsAnd world) (fun _ state => state) (.inr (claim, before))) (hearing claim) []
                heard).run (state, cells)) >>= finishWith) := by
              rw [reading.replay_run drawing.draw (drawsAnd world) claim said heard translatedSaid
                state cells own]
          _ = _ := by
              congr 1
              rw [bind_map_left]
              refine bind_congr fun found => ?_
              rcases found with ⟨_ | ⟨path, transcript⟩, state', table'⟩
              · simp
              · simp [StateT.run_mk, pathFree state claim path transcript answer]

end

@[expose] public section

variable [DecidableEq Claim] [DecidableEq Wire] [DecidableEq Message]
  [∀ type, SampleableType (Coin type)] {σ κ Answer : Type}

/-- **The route of a positional reading**: from state restoration of the hearing of wire
messages to state restoration of the hearing that it reads, with no loss. -/
noncomputable def PositionalReading.route (reading : PositionalReading other hearing)
    (drawing : Drawing CoinType Coin) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (pathFree : ∀ left claim path transcript answer,
      won left claim path transcript answer = won left claim [] transcript answer)
    (noted : Claim × List Message → σ → σ) (notedWire : Claim × List Wire → σ → σ)
    (notes : ∀ key state, notedWire key state = reading.notes noted key state) :
    Route (stateRestoration drawing other (unifSpec + rest) (drawsAnd world) initial
        (beside classes) (fun left claim _ transcript answer => won left claim [] transcript answer)
        notedWire)
      [stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
        (beside classes) won noted] :=
  have law := reading.restoration_le drawing rest world initial classes won pathFree noted
    notedWire notes
  { constructions := (⟨reading.toRead, fun budget => budget, law.1⟩, ())
    error := fun _ advantages => advantages.headD 0
    monotone := fun _ _ _ related => by
      cases related with
      | nil => exact le_rfl
      | cons first _ => exact first
    bound := law.2 }

/-- **From the non-interactive game of a hearing of wire messages to state restoration of the
hearing that it reads**: the route of a line of wire messages, generic in the hearing, and then
the route of the positional reading. -/
noncomputable def PositionalReading.lineRoute {Bytes : Type} [DecidableEq Bytes]
    (reading : PositionalReading other hearing) (line : Line Claim Wire Bytes)
    (drawing : Drawing CoinType Coin) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (pathFree : ∀ left claim path transcript answer,
      won left claim path transcript answer = won left claim [] transcript answer)
    (noted : Claim × List Message → σ → σ) (notedWire : Claim × List Wire → σ → σ)
    (notes : ∀ key state, notedWire key state = reading.notes noted key state) :
    Route (nonInteractive line drawing other (unifSpec + rest) (drawsAnd world) initial
        (beside classes) (fun left claim _ transcript answer => won left claim [] transcript answer)
        notedWire)
      [stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
        (beside classes) won noted] :=
  (line.route drawing other rest world initial classes
    (fun left claim _ transcript answer => won left claim [] transcript answer)
    notedWire).substitute
    (reading.route drawing rest world initial classes won pathFree noted notedWire notes)

end

end Restoration

/-! ## A hearing of wire messages built from a positional reader -/

section Through

variable {Wire Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type}

@[expose] public section

/-- **The hearing of wire messages that a positional reader gives**: each node that hears hears
a wire message, reads it as the reader at the wire messages before it reads it, and goes on as
the hearing goes on at what it reads; a wire message that reads as nothing is a rejection. Coins
and ends are kept. -/
def Hearing.through (readAt : List Wire → Wire → Option Message) :
    List Wire → Hearing Message CoinType Coin Transcript → Hearing Wire CoinType Coin Transcript
  | _, .done transcript => .done transcript
  | _, .reject => .reject
  | place, .hear next => .hear fun said =>
    (readAt place said).elim .reject fun message =>
      Hearing.through readAt (place ++ [said]) (next message)
  | place, .coin type next => .coin type fun value => Hearing.through readAt place (next value)

/-- Reads of one hearing of wire messages are reads of an equal one. -/
def Hearing.Reads.congrLeft {other other' : Hearing Wire CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (same : other = other')
    (reads : Hearing.Reads other hearing) : Hearing.Reads other' hearing :=
  same ▸ reads

/-- The hearing that a positional reader gives reads the hearing node by node. -/
def Hearing.through_reads (readAt : List Wire → Wire → Option Message) :
    (place : List Wire) → (hearing : Hearing Message CoinType Coin Transcript) →
      Hearing.Reads (Hearing.through readAt place hearing) hearing
  | _, .done transcript => .done transcript
  | _, .reject => .reject
  | place, .hear next => .hear (readAt place)
      (fun said message found => Hearing.Reads.congrLeft (by rw [found]; rfl)
        (Hearing.through_reads readAt (place ++ [said]) (next message)))
      (fun said unread => by rw [unread]; rfl)
  | place, .coin _ next => .coin fun value => Hearing.through_reads readAt place (next value)

end

public section

/-- Reads carried to an equal hearing of wire messages are positional where they are. -/
theorem Hearing.Reads.positional_congrLeft (readAt : List Wire → Wire → Option Message)
    {other other' : Hearing Wire CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (same : other = other')
    (reads : Hearing.Reads other hearing) (place : List Wire) :
    (reads.congrLeft same).Positional readAt place ↔ reads.Positional readAt place := by
  subst same
  rfl

/-- The reads of the hearing that a positional reader gives are positional at that reader. -/
theorem Hearing.through_positional (readAt : List Wire → Wire → Option Message) :
    (place : List Wire) → (hearing : Hearing Message CoinType Coin Transcript) →
      (Hearing.through_reads readAt place hearing).Positional readAt place
  | _, .done _ => trivial
  | _, .reject => trivial
  | place, .hear next => by
    refine ⟨fun said => .inl rfl, fun said message found => ?_⟩
    exact (Hearing.Reads.positional_congrLeft readAt _ _ _).2
      (Hearing.through_positional readAt (place ++ [said]) (next message))
  | place, .coin _ next => fun value => Hearing.through_positional readAt place (next value)

end

@[expose] public section

/-- **The positional reading that a reader gives**: the hearing of wire messages through a reader
that reads one to one at each place reads the hearing by position. -/
def PositionalReading.ofReader {Claim : Type}
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    (readAt : Claim → List Wire → Wire → Option Message)
    (oneToOne : ∀ claim place said said' message, readAt claim place said = some message →
      readAt claim place said' = some message → said = said') :
    PositionalReading (fun claim => Hearing.through (readAt claim) [] (hearing claim)) hearing where
  readAt := readAt
  reads claim := Hearing.through_reads (readAt claim) [] (hearing claim)
  positional claim := Hearing.through_positional (readAt claim) [] (hearing claim)
  oneToOne := oneToOne

/-- A hearing reads itself, each message as itself. -/
def Hearing.Reads.self : (hearing : Hearing Message CoinType Coin Transcript) →
    Hearing.Reads hearing hearing
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => .hear some (fun said message found => by
      cases found
      exact Hearing.Reads.self (next said)) (fun _ unread => by cases unread)
  | .coin _ next => .coin fun value => Hearing.Reads.self (next value)

end

public section

/-- A hearing reads itself by position, at the reader of each place that reads each message as
itself. -/
theorem Hearing.Reads.self_positional :
    (hearing : Hearing Message CoinType Coin Transcript) → (place : List Message) →
      (Hearing.Reads.self hearing).Positional (fun _ said => some said) place
  | .done _, _ => trivial
  | .reject, _ => trivial
  | .hear next, place => by
    refine ⟨fun said => .inl rfl, fun said message found => ?_⟩
    cases found
    exact Hearing.Reads.self_positional (next said) (place ++ [said])
  | .coin _ next, place => fun value => Hearing.Reads.self_positional (next value) place

end

@[expose] public section

/-- **A hearing reads itself by position and one to one**: the form over the messages themselves
is the instance at the reader that reads each message as itself. -/
def PositionalReading.self {Claim : Type}
    (hearing : Claim → Hearing Message CoinType Coin Transcript) :
    PositionalReading hearing hearing where
  readAt _ _ said := some said
  reads claim := Hearing.Reads.self (hearing claim)
  positional claim := Hearing.Reads.self_positional (hearing claim) []
  oneToOne _ _ _ _ _ found found' := Option.some.inj (found.trans found'.symm)

end

end Through

end Demonstrandum
