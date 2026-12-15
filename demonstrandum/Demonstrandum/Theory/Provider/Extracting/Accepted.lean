module

public import Demonstrandum.Theory.Provider.Extracting.Players

/-!
# The ideal half of the transfer of a provider all of whose labels extract

After one play of the given player in the world of a package's committed game, the ideal
decision at the extracted payloads accepts a claim that is not valid no more often than the
built player of the ideal game wins (`Provider.extracting_accepted_le`). At each play the cells
of the interaction are answered alike under the resolution of commitments, whose payloads are
extracted from the logs at which the play saw them, and the built player's walk gives the
transcript of the replay (`Provider.accepted_le_of_extracts`). Heard values beyond the bound
give no transcript (`splitAtEnd_bind_eq_none_of_heardAtMost`), whatever the opening phase does
after the interaction, so this half does not need the opening phase to hear first.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Route

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

section Accepted

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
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

open Classical in
/-- The advantage of the built player of the ideal game: after one play of the given player in
the world of a package's committed game, the walk of the ideal interaction along the values
heard, each commitment beside the payload extracted from the log at which the play saw it, over
the ideal table of the table that the play left; then the replay of the values up to the end,
and the ideal verdict. -/
theorem Provider.extractingIdeal_advantage
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.ideal names drawing valid).advantage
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
  simp only [Provider.ideal, NamedInteraction.idealGame, Interaction.stateRestoration]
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

omit [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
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

open Classical in
/-- **The accepting referee at one noted play, by the walk of the ideal interaction.** At one
play whose table has every key's commitments seen, the replay of the heard values reaches a
transcript of the interaction, and an opening after it, at which the ideal decision accepts a
claim that is not valid, each commitment beside the payload extracted from the log at which the
play saw it, no more often than the walk of the ideal interaction along the values with their
payloads, over the ideal table, and the replay of the values up to its end give a transcript
that the ideal decision accepts at a claim that is not valid. The cells of the interaction are
answered alike under the resolution of commitments (`splitAtEnd_coupled`), and the replay after
the walk gives the walk's transcript (`replay_of_splitAtEnd`). -/
theorem Provider.accepted_le_of_extracts
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) (claim : Claim)
    (heard : List (Heard Plain Label Com)) (trace : CommitmentPackage.Trace τ prim Label Com)
    (cache : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (held : cellsSeen messages (trace, cache)) :
    Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' cache >>=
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
        (claim, before)) (P.afterInteraction most) heard ((names.over Com).hearing claim) []
      messages (atMost claim) long
    simp only [Provider.replayOpened]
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
      Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' cache >>=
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
    have unfolded : ∀ (continuation : Option ((View × Handles Label Com) × P.Opened) →
        ProbComp Bool),
        (P.replayOpened most names drawing claim heard).run' cache >>= continuation =
          (splitAtEnd drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
            ((names.hearing claim).positioned []) [] heard).run cache >>= fun split =>
            (replayAfterSplit drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
              (P.afterInteraction most) split.1).run' split.2 >>= continuation := by
      intro continuation
      simp only [Provider.replayOpened, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
      rfl
    rw [unfolded, bind_map_left, StateT.run'_eq, bind_map_left]
    refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _
      fun split _ => ?_
    rcases split with ⟨_ | ⟨transcript, before, rest⟩, after⟩
    · simp [replayAfterSplit]
    simp only [replayAfterSplit, Provider.afterInteraction, replay_map, StateT.run'_eq,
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

end Accepted

open Classical in
/-- **The built player of the ideal game wins as often as the ideal decision of one noted play
accepts.** After one play of the given player in the world of a package's committed game, the
probability that the replay of the heard values reaches a transcript of the interaction, and an
opening after it, at which the ideal decision, at the commitments each beside the payload
extracted from the log at which the play saw it, accepts a claim that is not valid, is at most
the ideal game's advantage of the built player of the ideal game. At each play the cells of
the interaction are answered alike under the resolution of commitments, each commitment seen
at the same log, and the walk of the built player gives the transcript of the replay
(`Provider.accepted_le_of_extracts`). -/
theorem Provider.extracting_accepted_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
        (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
      fun played => (P.replayOpened most names drawing played.1.1 played.1.2.1).run' played.2.2 >>=
        fun opened => opened.elim (pure false) fun found =>
          pure (decide ((names.acceptance.ideal Com P.read).accepts played.1.1
            (found.1.1, found.1.2.map fun entry =>
              (⟨entry.1, (entry.2, extract entry.1 entry.2
                ((played.2.1.2.2.note played.2.1.2.1
                  (Heard.handles (played.1.2.1.take messages))).logOf entry))⟩ :
                (label : Label) × Salted Com Payload label)) () ∧
            ¬ valid played.1.1))}[outcome = true] ≤
      (P.ideal names drawing valid).advantage
        (Provider.extractingIdeal extract names P.read drawing messages world start player) := by
  rw [P.extractingIdeal_advantage extract names messages drawing world start valid player]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played member => ?_
  exact P.accepted_le_of_extracts extract names most messages atMost drawing valid
    played.1.1 played.1.2.1 played.2.1 played.2.2
    (simulateQ_run_preserves_inv_of_query _ (cellsSeen messages)
      (fun asked state held => cellsSeen_query messages world asked state held) (player ())
      ((start, [], []), ∅) (cellsSeen_empty messages _) played member)

end Route

end

end Demonstrandum
