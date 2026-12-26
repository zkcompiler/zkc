module

public import Demonstrandum.Theory.Opening.Replay
public import Demonstrandum.Theory.Interaction.Along

/-!
# The ideal half of the transfer of rules all of whose labels extract

The built player of the ideal game (`Provider.extractingIdeal`, in
`Opening.Players`), taken at the read of the rules, runs the given player, resolves
each commitment among the first `messages` heard values to the payload extracted at the log at
which it was first seen (`resolvingPackage`, in the same module), and walks the ideal
interaction along the resolved values to its end. Its advantage in the ideal game
(`NamedInteraction.idealGame`) is written after one play of the given player in the world of
the committed game (`Rules.extractingIdeal_advantage`): the chance that the walk along the
resolved values, and the replay of the values up to its end over the ideal cells
(`CommitmentPackage.idealCells`), give a transcript that the acceptance of the ideal
interaction accepts at a claim that is not valid.

At one play whose trace and table are related (`cellsSeen`), the chance that `walkThenReplay` (in
`Opening.Replay`) finds a transcript whose handles, each with the payload extracted at the log
of its commitment, the ideal interaction accepts at a claim that is not valid, is at most that
chance (`Rules.accepted_le_of_extracts`). Heard values beyond the bound of the compiled hearing
give no transcript (`splitAtEnd_bind_eq_none_of_heardAtMost`). Within it the event is bounded
by the walk of the interaction alone, the opening phase forgotten; the walks of the interaction
at commitments and at salted payloads are coupled under the resolution of commitments
(`splitAtEnd_coupled`, in `Interaction.Split`); and the replay of the values up to the end of a
walk gives the walk's transcript (`replay_of_splitAtEnd`).

So, over the whole play, the ideal event after `walkThenReplay` is no more often than the built
player wins the ideal game (`Rules.extracting_accepted_le`); the relation of trace and table holds
at the start and is kept by every query (`cellsSeen_empty`, `cellsSeen_query`). The opening phase is
not asked to hear first here.

The walk to the end of a hearing in a world that keeps another state beside the table of a game is
the walk over the table alone (`splitAtEnd_tableWorld`). An event after a computation over a state
is compared with an event after the computation and a continuation by one comparison at each value
and state that the computation may give (`prEvent_run'_bind_le`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## The walk of a game with a table, and events after a computation over a state -/

section Walk

variable {CoinType : Type} {Coin : CoinType → Type} {Claim : Type} [DecidableEq Claim]

/-- The walk of a game with a table, whose world keeps another state beside the table, is the
walk over the table alone, and keeps the other state. -/
theorem splitAtEnd_tableWorld {Message Transcript Seed κ σ : Type} [DecidableEq Message]
    [SampleableType Seed] {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (state : σ) (cache : (Cells Claim Message Seed).QueryCache) :
    (splitAtEnd draw (fun before => tableWorld world (fun _ (state : σ) => state)
        (.inr (claim, before))) hearing before heard).run (state, cache) =
      (fun result => (result.1, (state, result.2))) <$>
        (splitAtEnd draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
          hearing before heard).run cache := by
  let beside : {α : Type} → StateT (Cells Claim Message Seed).QueryCache ProbComp α →
      StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp α := fun computation =>
    StateT.mk fun state => (fun result => (result.1, (state.1, result.2))) <$>
      computation.run state.2
  have cells : (fun before => tableWorld world (fun _ (state : σ) => state)
      (.inr (claim, before))) = fun before =>
        beside ((Cells Claim Message Seed).randomOracle (claim, before)) := by
    funext before
    refine StateT.ext fun state => ?_
    simp [tableWorld, beside]
  rw [cells, splitAtEnd_of_monad_map (m := StateT (Cells Claim Message Seed).QueryCache ProbComp)
    (n := StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp) beside ?_ ?_ draw
    (fun before => (Cells Claim Message Seed).randomOracle (claim, before))]
  · simp [beside]
  · intro α value
    refine StateT.ext fun state => ?_
    simp [beside]
  · intro α β first rest
    refine StateT.ext fun state => ?_
    simp [beside]

end Walk

/-- An event after a computation over a state is compared with an event after the computation
and a continuation over the state by one comparison at each value and state that the
computation may give. -/
theorem prEvent_run'_bind_le {σ α : Type} (computation : StateT σ ProbComp α) (state : σ)
    (first : α → ProbComp Bool) (second : α → StateT σ ProbComp Bool)
    (compared : ∀ result ∈ support (computation.run state),
      Pr{let outcome ← first result.1}[outcome = true] ≤
        Pr{let outcome ← (second result.1).run' result.2}[outcome = true]) :
    Pr{let outcome ← computation.run' state >>= first}[outcome = true] ≤
      Pr{let outcome ← (computation >>= second).run' state}[outcome = true] := by
  have left : computation.run' state >>= first =
      computation.run state >>= fun result => first result.1 := by
    simp [StateT.run'_eq]
  have right : (computation >>= second).run' state =
      computation.run state >>= fun result => (second result.1).run' result.2 := by
    simp [StateT.run'_eq]
  rw [left, right]
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ compared

end

end Demonstrandum

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

open Classical

/- The built player of the ideal game is `Provider.extractingIdeal`, of `Opening.Players`. Only the
read function describes its ideal run. -/
/-- The advantage of `Provider.extractingIdeal` in the ideal game, after one play of the given
player: the chance that the walk and the replay of the resolved values over the ideal cells give
a transcript that the ideal interaction accepts at a claim that is not valid. -/
theorem Rules.extractingIdeal_advantage
    (P : Rules prim Com Payload Position Reply Evidence)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (names.idealGame Com P.read drawing valid).advantage
        (Provider.extractingIdeal extract names P.read drawing messages world start player) =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played => (do
          let resolved := (resolvingPackage (Plain := Plain) (Position := Position)
            (Reply := Reply) extract).resolve messages (played.2.1.2.2.note played.2.1.2.1
              (Heard.handles (played.1.2.1.take messages))) 0 (played.1.2.1.take messages)
          let found ← splitAtEnd drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (played.1.1, before))
            ((names.ideal Com P.read).hearing played.1.1) [] resolved
          let replayed ← replay drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (played.1.1, before))
            ((names.ideal Com P.read).hearing played.1.1) []
            ((found.map fun found : (View × Handles Label (Salted Com Payload)) ×
              List (Heard Plain Label (Salted Com Payload)) ×
                List (Heard Plain Label (Salted Com Payload)) => found.2.1).getD resolved)
          pure (replayed.elim false fun found =>
            decide ((names.acceptance.ideal Com P.read).accepts played.1.1 found.2 () ∧
              ¬ valid played.1.1))).run'
          ((resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
            extract).idealCells messages played.2.1.2.2 played.2.2)}[outcome = true] := by
  simp only [NamedInteraction.idealGame, Interaction.stateRestoration]
  rw [stateRestoration_advantage]
  simp only [Provider.extractingIdeal, simulateQ_bind, StateT.run_bind]
  rw [show ((), (∅ : (Cells Claim (Heard Plain Label (Salted Com Payload))
      drawing.Seed).QueryCache)) =
    ((), (resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
      extract).idealCells messages ([] : Seen prim Label Com) ∅) by
      rw [CommitmentPackage.idealCells_empty]]
  rw [run_simulateQ_idealHandler _ messages world (player ()) (start, [], []) ∅
    (cellsSeen_empty messages _)]
  simp only [bind_map_left, bind_assoc]
  congr 2
  refine bind_congr fun played => ?_
  rw [← splitAtEnd_of_monad_map (fun computation => simulateQ (tableWorld ownDraws
    fun _ (state : Unit) => state) computation) (fun value => simulateQ_pure _ value)
    (fun first rest => simulateQ_bind _ first rest)]
  simp only [simulateQ_spec_query]
  rw [splitAtEnd_tableWorld]
  simp only [simulateQ_pure, StateT.run_pure, bind_map_left, pure_bind, StateT.run'_eq,
    StateT.run_bind, map_bind]
  refine bind_congr fun found => ?_
  refine bind_congr fun replayed => ?_
  rcases replayed with ⟨_ | ⟨path, transcript⟩, state⟩ <;> simp

/-- Coupling with the ideal cells after the prefix has been resolved. -/
theorem Rules.accepted_le_of_extracts
    (P : Rules prim Com Payload Position Reply Evidence)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (format : Format Plain Reply Evidence) (messages : Nat)
    (atMost : ∀ claim, ((P.compile format names).hearing claim).heardAtMost messages)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) (claim : Claim)
    (heard : List (Heard Plain Label Com)) (trace : CommitmentPackage.Trace τ prim Label Com)
    (cache : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (held : cellsSeen messages (trace, cache)) :
    Pr{let outcome ← (walkThenReplay format names drawing claim heard).run' cache >>=
        fun opened => opened.elim (pure false) fun found =>
          pure (decide ((names.acceptance.ideal Com P.read).accepts claim
            (found.1.1, found.1.2.map fun entry =>
              (⟨entry.1, (entry.2, extract entry.1 entry.2
                ((trace.2.2.note trace.2.1 (Heard.handles (heard.take messages))).logOf
                  entry))⟩ : (label : Label) × Salted Com Payload label)) () ∧
            ¬ valid claim))}[outcome = true] ≤
      Pr{let outcome ← (do
          let resolved := (resolvingPackage (Plain := Plain) (Position := Position)
            (Reply := Reply) extract).resolve messages (trace.2.2.note trace.2.1
              (Heard.handles (heard.take messages))) 0 (heard.take messages)
          let found ← splitAtEnd drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (claim, before))
            ((names.ideal Com P.read).hearing claim) [] resolved
          let replayed ← replay drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (claim, before))
            ((names.ideal Com P.read).hearing claim) []
            ((found.map fun found : (View × Handles Label (Salted Com Payload)) ×
              List (Heard Plain Label (Salted Com Payload)) ×
                List (Heard Plain Label (Salted Com Payload)) => found.2.1).getD resolved)
          pure (replayed.elim false fun found =>
            decide ((names.acceptance.ideal Com P.read).accepts claim found.2 () ∧
              ¬ valid claim))).run'
          ((resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
            extract).idealCells messages trace.2.2 cache)}[outcome = true] := by
  rcases Nat.lt_or_ge messages heard.length with long | short
  · refine le_trans (le_of_eq ?_) zero_le
    have nothing := splitAtEnd_bind_eq_none_of_heardAtMost
      (m := StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp)
      drawing.draw (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before)) (openingHearing format names claim) heard
        ((names.over Com).hearing claim) []
      messages (atMost claim) long
    simp only [walkThenReplay]
    rw [nothing]
    simp
  rw [List.take_of_length_le short]
  set package := resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
    extract with packageDef
  set seen := trace.2.2.note trace.2.1 (Heard.handles heard) with seenDef
  rw [CommitmentPackage.resolve_eq_map package messages seen 0 heard (by simpa using short)]
  have hearingOver : (names.over Com).hearing claim = (names.hearing claim).positioned [] := rfl
  have hearingIdeal : (names.ideal Com P.read).hearing claim =
      (names.hearing claim).positioned [] := rfl
  -- The committed event is no more often than the walk of the interaction gives a transcript
  -- that the ideal decision accepts.
  have walked :
      Pr{let outcome ← (walkThenReplay format names drawing claim heard).run' cache >>=
          fun opened => opened.elim (pure false) fun found =>
            pure (decide ((names.acceptance.ideal Com P.read).accepts claim
              (found.1.1, found.1.2.map (package.attachHandle seen)) () ∧
              ¬ valid claim))}[outcome = true] ≤
        Pr{let outcome ← (Option.map (fun found : (View × Handles Label Com) ×
              List (Heard Plain Label Com) × List (Heard Plain Label Com) =>
              ((found.1.1, found.1.2.map (package.attachHandle seen)), found.2.1.map
                (package.attach seen), found.2.2.map (package.attach seen))) <$>
            (splitAtEnd drawing.draw (fun before =>
                (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
              ((names.hearing claim).positioned []) [] heard).run' cache) >>= fun split =>
            pure (split.elim false fun found =>
              decide ((names.acceptance.ideal Com P.read).accepts claim found.1 () ∧
                ¬ valid claim))}[outcome = true] := by
    rw [walkThenReplay_unfold, bind_map_left, StateT.run'_eq, bind_map_left]
    refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _
      fun split _ => ?_
    rcases split with ⟨_ | ⟨transcript, before, rest⟩, after⟩
    · simp [replayAfterSplit]
    simp only [replayAfterSplit, openingHearing, replay_map, StateT.run'_eq,
      StateT.run_map, Functor.map_map, bind_map_left, Option.map_some, Option.elim_some]
    refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _ fun replayed _ => ?_
    rcases replayed with ⟨_ | ⟨path, opened⟩, state⟩
    · simp
    · exact le_rfl
  refine walked.trans ?_
  -- The walks of the two interactions are coupled under the resolution of commitments.
  have coupled := splitAtEnd_coupled (package.attach seen) messages claim
    (package.attachHandle seen) drawing.draw
    (Function.LeftInverse.injective (package.withoutPayload_attach seen))
    (package.named_attach seen) (fun message => package.handles_map_attach seen [message])
    heard (names.hearing claim) [] [] cache (package.idealCells messages trace.2.2 cache)
    (by simpa using short) (package.cellsRelated_idealCells messages claim trace _ cache held)
  simp only [List.map_nil] at coupled
  rw [EvalDistEq.prEvent_eq (coupled.bind_left _) (· = true), hearingIdeal]
  -- The replay of the values up to the end of the walk gives the walk's transcript.
  refine prEvent_run'_bind_le _ _ _ _ fun split member => ?_
  rcases split with ⟨_ | found, after⟩
  · simp
  obtain ⟨-, replayed⟩ := replay_of_splitAtEnd drawing.draw claim _ _ [] _ _ member
  obtain ⟨consumed, prefixed, replays⟩ := replayed found rfl
  obtain ⟨path, replayRun⟩ := replays after le_rfl
  rw [List.nil_append] at prefixed
  simp only [Option.map_some, Option.getD_some, prefixed]
  rw [StateT.run'_eq, StateT.run_bind, replayRun]
  simp

/-- The walk dominates acceptance at the extracted payloads. -/
theorem Rules.extracting_accepted_le
    (P : Rules prim Com Payload Position Reply Evidence)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (format : Format Plain Reply Evidence) (messages : Nat)
    (atMost : ∀ claim, ((P.compile format names).hearing claim).heardAtMost messages)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
        (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
      fun played => (walkThenReplay format names drawing played.1.1
          played.1.2.1).run' played.2.2 >>=
        fun opened => opened.elim (pure false) fun found =>
          pure (decide ((names.acceptance.ideal Com P.read).accepts played.1.1
            (found.1.1, found.1.2.map fun entry =>
              (⟨entry.1, (entry.2, extract entry.1 entry.2
                ((played.2.1.2.2.note played.2.1.2.1
                  (Heard.handles (played.1.2.1.take messages))).logOf entry))⟩ :
                (label : Label) × Salted Com Payload label)) () ∧
            ¬ valid played.1.1))}[outcome = true] ≤
      (names.idealGame Com P.read drawing valid).advantage
        (Provider.extractingIdeal extract names P.read drawing messages world start player) := by
  rw [P.extractingIdeal_advantage extract names messages drawing world start valid player]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played member => ?_
  exact P.accepted_le_of_extracts extract names format messages atMost drawing valid
    played.1.1 played.1.2.1 played.2.1 played.2.2
    (simulateQ_run_preserves_inv_of_query _ (cellsSeen messages)
      (fun asked state held => cellsSeen_query messages world asked state held) (player ())
      ((start, [], []), ∅) (cellsSeen_empty messages _) played member)

end

end Demonstrandum.Opening
