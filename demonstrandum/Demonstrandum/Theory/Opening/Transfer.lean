module

public import Demonstrandum.Theory.Opening.Verdict
public import Demonstrandum.Theory.Opening.IdealHalf

/-!
# The transfer of rules all of whose labels extract

Rules all of whose labels extract (`P.holding l = .extracts (extract l)`), at an interaction at
names that hears at most `messages` values and whose decision is `Bounded` at a tariff, a
count and a work (in `Opening.Core`), have a transfer: the committed game is bounded by the
ideal game of the interaction and the provider's game. The compiled interaction then hears at
most `messages + count` values (`compiled_count`, in `Opening.Resources`), and the two built
players are taken at that bound.

**The bound** (`Rules.committed_le`). At any player, the advantage of the committed game
(`Rules.committed`) is at most the advantage of the built player of the ideal game
(`Provider.extractingIdeal`, in `Opening.Players`) in the ideal game, plus the
advantage of the built player of the provider's game (`Rules.providerPlayer`, in `Opening.Players`)
in that game (`Rules.game`). No consistency of the replies to one query is assumed. Both
advantages are read after one play of the given player and one walk of the interaction
(`Rules.committed_noted`, `Rules.claims_noted`, in `Opening.Replay`). At each play, values
heard beyond the bound give no transcript; otherwise the opening phase draws no coin, and its
replay after the walk gives a transcript whose result is `Recorded` at the handles heard
(`driveDecision_recorded`, in `Opening.Reading`, and `position_fits`, in `Opening.Located`). There
`Rules.verdict_le` (in `Opening.Verdict`) splits the committed verdict into the ideal event at
the extracted payloads and the win of the provider's referee, and the ideal event is bounded by
the ideal player (`Rules.extracting_accepted_le`, in `Opening.IdealHalf`).

**The replay of the opening phase.** The replay of a process that draws no coin is a value: it reads
no cell, and a transcript that it finds has every property of the process's transcripts
(`replay_of_blocksAtMost_zero`, from the replay of a process that hears, one value at a time,
`replay_hear_nil` and `replay_hear_cons`).

**The routes.** `Rules.extractingRoute` is this bound as a route from the committed game to the
ideal game and the provider's game, with error the sum of the two advantages: its constructions
are the two built players, their counts (`extractingIdealCounts`,
`CommitmentPackage.extractionCounts`) and the budgets that they keep (`Rules.ideal_within`,
`Rules.claims_within`, in `Opening.Players`). `Rules.transfer` starts it at the game over wire
messages (`Rules.overWire`): given a reading of the wire as the compiled hearing
(`PositionalReading`), the route of the line (`Rules.wireRoute`, in `Opening.Games`) takes that
game to the committed game, and the route of extraction is put in its place. `deploy` (in
`Opening.Games`) joins the transfer with evidence at the ideal game and a certificate of the
provider's game.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## The replay of a process that hears, and of one that draws no coin -/

section Openings

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)

/-- A process that hears, replayed on no more values, gives nothing. -/
theorem replay_hear_nil (next : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) :
    replay draw cell (.hear next) before [] = pure none := by
  simp [replay, settle]

/-- A process that hears, replayed on a value and more, is the process after the value replayed
on the rest, with the value heard first. -/
theorem replay_hear_cons (next : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) (message : Message) (rest : List Message) :
    replay draw cell (.hear next) before (message :: rest) =
      Option.map (fun found => (.heard message :: found.1, found.2)) <$>
        replay draw cell (next message) (before ++ [message]) rest := by
  simp only [replay, settle, pure_bind, List.nil_append, map_eq_bind_pure_comp]
  rfl

end Openings

section Coinless

variable {Message CoinType : Type} {Coin : CoinType → Type} {α Seed : Type}

/-- **The replay of a process that draws no coin is a value.** It reads no cell, and a
transcript that it finds has every property of the process's transcripts. -/
theorem replay_of_blocksAtMost_zero {m : Type → Type} [Monad m] [LawfulMonad m]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    {hearing : Hearing Message CoinType Coin α} {holds : α → Prop}
    (coinless : hearing.blocksAtMost 0) (ends : hearing.EndsWith holds)
    (before heard : List Message) :
    ∃ found, replay draw cell hearing before heard = pure found ∧
      ∀ ended, found = some ended → holds ended.2 := by
  induction heard generalizing hearing before with
  | nil =>
    cases hearing with
    | done transcript =>
      refine ⟨_, replay_done_nil draw cell transcript before, ?_⟩
      rintro _ ⟨⟩
      exact ends
    | reject => exact ⟨none, replay_reject draw cell before [], by simp⟩
    | coin => exact coinless.elim
    | hear next => exact ⟨none, replay_hear_nil draw cell next before, by simp⟩
  | cons value rest step =>
    cases hearing with
    | done transcript =>
      exact ⟨none, replay_done_cons draw cell transcript before value rest, by simp⟩
    | reject => exact ⟨none, replay_reject draw cell before (value :: rest), by simp⟩
    | coin => exact coinless.elim
    | hear next =>
      obtain ⟨found, same, ended⟩ := step (coinless value) (ends value) (before ++ [value])
      rw [replay_hear_cons, same, map_pure]
      refine ⟨_, rfl, ?_⟩
      rintro result isSome
      obtain ⟨inner, wasSome, rfl⟩ := Option.map_eq_some_iff.mp isSome
      exact ended inner wasSome

end Coinless

end

end Demonstrandum

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable [DecidableEq Label] (P : Rules prim Com Payload Position Reply Evidence)
  (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

variable [DecidableEq Plain] [DecidableEq Claim] [∀ l, DecidableEq (Com l)]
  [∀ l, DecidableEq (Payload l)] [∀ t, SampleableType (Coin t)]
  (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
  (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)

variable (extract : ∀ l, Com l → QueryLog prim → Payload l)
  (tariff : Label → Nat) (messages count work : Nat)

/-- The committed game is bounded by the two built players, with the sum of their
advantages. No consistency of replies is assumed. -/
theorem Rules.committed_le
    (extracts : ∀ l, P.holding l = .extracts (extract l))
    (heard : ∀ claim, (names.hearing claim).heardAtMost messages)
    (bounded : Bounded names tariff count work) (player) :
    (P.committed format names drawing world start classes valid).advantage player ≤
      (names.idealGame Com P.read drawing valid).advantage
        (Provider.extractingIdeal extract names P.read drawing (messages + count) world start
          player) +
      (P.game tariff count work world start classes).advantage
        (P.providerPlayer format names drawing (messages + count) player) := by
  have atMost := fun claim => compiled_count P format names tariff claim (heard claim) bounded
  refine le_trans ?_ (add_le_add
    (P.extracting_accepted_le extract names format (messages + count) atMost
      drawing world start valid player) le_rfl)
  rw [P.committed_noted format names drawing world start classes valid (messages + count) player,
    P.claims_noted format names drawing world start classes tariff (messages + count) count work
      player]
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun played _ => ?_
  rcases played with ⟨⟨claim, given, ⟨⟩⟩, trace, cache⟩
  dsimp only
  rcases Nat.lt_or_ge (messages + count) given.length with long | short
  · have nothing := splitAtEnd_bind_eq_none_of_heardAtMost
      (m := StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp)
      drawing.draw (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before)) (openingHearing format names claim) given
        ((names.over Com).hearing claim) []
      (messages + count) (atMost claim) long
    unfold walkThenReplay
    rw [nothing]
    simp
  rw [List.take_of_length_le short, walkThenReplay_unfold, walkThenReplay_unfold,
    walkThenReplay_unfold]
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun split member => ?_
  rw [splitAtEnd_positioned_filter] at member
  simp only [StateT.run_map, support_map, Set.mem_image] at member
  obtain ⟨⟨found, after⟩, _, rfl⟩ := member
  rcases found with _ | ⟨⟨view, handles⟩, before, rest⟩
  · simp [replayAfterSplit]
  by_cases holds : SplitPositioned [] [] given ((view, handles), before, rest)
  swap
  · simp [Option.filter, holds, replayAfterSplit]
  simp only [Option.filter_some, decide_eq_true holds, ↓reduceIte, replayAfterSplit]
  have shape : (openingHearing format names claim (view, handles)).EndsWith fun tr =>
      tr.1 = (view, handles) ∧
      Recorded handles tariff count work ((names.over Com).decision claim (view, handles)).run
        tr.2 := by
    have good := position_fits handles _ Option.join tariff (bounded claim view)
    exact (driveDecision_recorded format handles tariff _ good.1 good.2).map fun _ h => ⟨rfl, h⟩
  obtain ⟨found, ran, ended⟩ := replay_of_blocksAtMost_zero
    (m := StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp)
    drawing.draw (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
      (claim, before)) (openingHearing_free format names claim _) shape before rest
  rw [ran]
  rcases found with _ | ⟨path, ⟨v, hs⟩, result⟩
  · simp
  obtain ⟨eq, correct⟩ := ended _ rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  simp only [map_pure, StateT.run'_eq, StateT.run_pure, pure_bind, Option.map_some,
    Option.elim_some]
  refine P.verdict_le names extract extracts tariff count work world valid trace
    claim _ _ result correct (Heard.handles given) ?_
  simp only [SplitPositioned, List.length_nil, List.drop_zero, List.nil_append] at holds
  intro entry member
  rw [← holds.2.1, Heard.handles_append, ← holds.2.2]
  exact List.mem_append_left _ member

/-- The route from the committed game to the ideal game and the provider's game: the two built
players with their counts and budgets, and the sum of their advantages as the error
(`Rules.committed_le`). -/
noncomputable def Rules.extractingRoute
    (extracts : ∀ l, P.holding l = .extracts (extract l))
    (heard : ∀ claim, (names.hearing claim).heardAtMost messages)
    (bounded : Bounded names tariff count work) :
    Route (P.committed format names drawing world start classes valid)
      [names.idealGame Com P.read drawing valid, P.game tariff count work world start classes] where
  constructions :=
    (⟨Provider.extractingIdeal extract names P.read drawing (messages + count) world start,
      extractingIdealCounts (messages + count),
      P.ideal_within format names drawing world start classes valid extract messages count⟩,
     ⟨P.providerPlayer format names drawing (messages + count),
      CommitmentPackage.extractionCounts (messages + count),
      P.claims_within format names drawing world start classes valid tariff messages count
        work⟩, ())
  error _ advantages := advantages.sum
  monotone _ _ _ related := List.Forall₂.sum_le_sum related
  bound _ player _ := by
    refine (P.committed_le format names drawing world start classes valid extract tariff
      messages count work extracts heard bounded player).trans_eq ?_
    simp only [Constructions.advantages, List.sum_cons, List.sum_nil, add_zero]

/-- From wire messages to the author's ideal game and the provider game.
`deploy` joins this route with evidence at the ideal game and a certificate of the
provider game. -/
noncomputable def Rules.transfer {Wire Bytes : Type} [DecidableEq Wire] [DecidableEq Bytes]
    (wire : Claim → Hearing Wire CoinType Coin (Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire Bytes)
    (reading : PositionalReading wire (P.compile format names).hearing)
    (extracts : ∀ l, P.holding l = .extracts (extract l))
    (heard : ∀ claim, (names.hearing claim).heardAtMost messages)
    (bounded : Bounded names tariff count work) :
    Route (P.overWire drawing world start classes valid wire line)
      [names.idealGame Com P.read drawing valid, P.game tariff count work world start classes] :=
  (P.wireRoute format names drawing world start classes valid wire line reading).substitute
    (P.extractingRoute format names drawing world start classes valid extract tariff
      messages count work extracts heard bounded)

end

end Demonstrandum.Opening
