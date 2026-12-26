module

public import Demonstrandum.Theory.Provider
public import Demonstrandum.Theory.Oracle.Salt
public import Demonstrandum.Theory.StateRestoration.TableRuns
public import VCVio.OracleComp.QueryTracking.RandomOracle.RoutingRelabel

/-!
# Hearings that hear alike, and the cells of a game asked through a map

Two hearing processes that hear alike through a map of heard values (`Hearing.Along`) draw the same
coins at a block and replay the values heard through the map as they replay the values themselves
(`replay_along`). A hearing process at names positioned at handles and at the handles through a map
hear alike (`Hearing.along_positioned`).

The cells of a game asked at the values through a one-to-one map (`cellLens`) are a random oracle as
the cells of the game are (`prEvent_randomOracleLoggedRun_cellLens`). So a player of state
restoration that asks and gives values through the map (`renamedPlayer`) has the experiment of the
player with its cells asked through the map (`restorationExperiment_renamed`).

The advantage in the ideal game of an interaction at names is the chance of the player's experiment
(`NamedInteraction.idealGame_advantage`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## Hearing processes that hear alike through a map -/

section Along

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

/-- Two hearing processes that hear alike through a map of heard values: they end together,
the second with the first's transcript carried, reject together, hear together, the second
after a value through the map standing where the first stands after the value, and draw the
same coins together. -/
inductive Hearing.Along (change : Message → Other) (carry : Transcript → Later) :
    Hearing Message CoinType Coin Transcript → Hearing Other CoinType Coin Later → Prop
  | done (transcript : Transcript) :
    Hearing.Along change carry (.done transcript) (.done (carry transcript))
  | reject : Hearing.Along change carry .reject .reject
  | hear {next : Message → Hearing Message CoinType Coin Transcript}
      {after : Other → Hearing Other CoinType Coin Later} :
    (∀ message, Hearing.Along change carry (next message) (after (change message))) →
    Hearing.Along change carry (.hear next) (.hear after)
  | coin (type : CoinType) {next : Coin type → Hearing Message CoinType Coin Transcript}
      {after : Coin type → Hearing Other CoinType Coin Later} :
    (∀ value, Hearing.Along change carry (next value) (after value)) →
    Hearing.Along change carry (.coin type next) (.coin type after)

/-- Two hearing processes that hear alike draw the same coins of a block from a seed, and stand
where they hear alike after it. -/
theorem Hearing.blockFrom_along {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    {change : Message → Other} {carry : Transcript → Later}
    {hearing : Hearing Message CoinType Coin Transcript} {other : Hearing Other CoinType Coin Later}
    (along : Hearing.Along change carry hearing other) (index : Nat) (seed : Seed) :
    Option.Rel (fun drawn drawn' => drawn'.1 = drawn.1.map (Path.Step.map change) ∧
        Hearing.Along change carry drawn.2 drawn'.2)
      (Hearing.blockFrom draw index hearing seed) (Hearing.blockFrom draw index other seed) := by
  induction along generalizing index with
  | done transcript => exact .some ⟨rfl, .done transcript⟩
  | reject => exact .some ⟨rfl, .reject⟩
  | hear alike => exact .some ⟨rfl, .hear alike⟩
  | coin type alike inner =>
    simp only [Hearing.blockFrom]
    cases draw index type seed with
    | none => exact .none
    | some value =>
      dsimp only
      have related := inner value (index + 1)
      revert related
      generalize Hearing.blockFrom draw (index + 1) _ seed = found
      generalize Hearing.blockFrom draw (index + 1) _ seed = found'
      intro related
      cases related with
      | none => exact .none
      | some related => exact .some ⟨by rw [related.1]; rfl, related.2⟩

/-- **The replay of values heard through a map.** Along two hearing processes that hear alike,
the replay of values through the map, with cells at the values heard, is the replay of the
values with cells at the values through the map, its path and transcript carried. -/
theorem replay_along {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Other → m Seed)
    {change : Message → Other} {carry : Transcript → Later} :
    (rest : List Message) → {hearing : Hearing Message CoinType Coin Transcript} →
    {other : Hearing Other CoinType Coin Later} → Hearing.Along change carry hearing other →
    (before : List Message) →
    replay draw cell other (before.map change) (rest.map change) =
      (Option.map fun found => (found.1.map (Path.Step.map change), carry found.2)) <$>
        replay draw (fun heard => cell (heard.map change)) hearing before rest
  | [], hearing, other, along, before => by
    rw [List.map_nil, replay.eq_1, replay.eq_1]
    cases along with
    | done transcript => simp [settle]
    | reject => simp [settle]
    | hear => simp [settle]
    | coin type alike =>
      simp only [settle, bind_map_left, map_bind]
      refine bind_congr fun seed => ?_
      have related := Hearing.blockFrom_along draw (.coin type alike) 0 seed
      revert related
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found'
      intro related
      cases related with
      | none => simp
      | some related =>
        rename_i drawn drawn'
        obtain ⟨coins, after⟩ := drawn
        obtain ⟨coins', after'⟩ := drawn'
        obtain ⟨paths, inner⟩ := related
        dsimp only at paths inner
        subst paths
        cases inner <;> simp
  | message :: rest, hearing, other, along, before => by
    rw [List.map_cons, replay.eq_2, replay.eq_2]
    have heard : ∀ (coins : Path Message CoinType Coin)
        {next : Message → Hearing Message CoinType Coin Transcript}
        {after : Other → Hearing Other CoinType Coin Later},
        (∀ message, Hearing.Along change carry (next message) (after (change message))) →
        (do
          let tail ← replay draw cell (after (change message))
            (before.map change ++ [change message]) (rest.map change)
          pure (tail.map fun (path, transcript) =>
            (coins.map (Path.Step.map change) ++ .heard (change message) :: path, transcript)) :
          m (Option (Path Other CoinType Coin × Later))) =
        (Option.map fun found => (found.1.map (Path.Step.map change), carry found.2)) <$>
          (do
            let tail ← replay draw (fun heard => cell (heard.map change)) (next message)
              (before ++ [message]) rest
            pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path, transcript)) :
            m (Option (Path Message CoinType Coin × Transcript))) := by
      intro coins next after alike
      rw [← List.map_singleton (f := change), ← List.map_append,
        replay_along draw cell rest (alike message) (before ++ [message])]
      simp only [map_bind, bind_map_left, map_pure]
      refine bind_congr fun found => ?_
      rcases found with _ | ⟨path, transcript⟩ <;> simp [Path.Step.map]
    cases along with
    | done transcript => simp [settle]
    | reject => simp [settle]
    | hear alike =>
      simp only [settle, pure_bind]
      exact heard [] alike
    | coin type alike =>
      simp only [settle, bind_map_left, map_bind]
      refine bind_congr fun seed => ?_
      have related := Hearing.blockFrom_along draw (.coin type alike) 0 seed
      revert related
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found'
      intro related
      cases related with
      | none => simp
      | some related =>
        rename_i drawn drawn'
        obtain ⟨coins, after⟩ := drawn
        obtain ⟨coins', after'⟩ := drawn'
        obtain ⟨paths, inner⟩ := related
        dsimp only at paths inner
        subst paths
        cases inner with
        | hear alike' => exact heard coins alike'
        | _ => simp

end Along

/-! ## Positioned hearing at handles through a map -/

section Positioned

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View : Type}
  {Handle Other : Label → Type}

/-- A hearing process at names positioned at handles and positioned at the handles through a
map hear alike through the map, and the transcript of the second keeps the handles through
the map. -/
theorem Hearing.along_positioned (change : ∀ label, Handle label → Other label) :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    (table : Handles Label Handle) →
    Hearing.Along (Heard.mapHandle change)
      (fun transcript => (transcript.1, Handles.mapHandle change transcript.2))
      (hearing.positioned table) (hearing.positioned (Handles.mapHandle change table))
  | .done view, table => .done (view, table)
  | .reject, _ => .reject
  | .hear next, table => .hear fun message => by
    have inner := Hearing.along_positioned change (next (message.named table.length))
      (table ++ Heard.handles [message])
    rw [Handles.mapHandle_append, ← Heard.handles_mapHandle] at inner
    rwa [Heard.named_mapHandle, Handles.length_mapHandle]
  | .coin type next, table => .coin type fun value =>
    Hearing.along_positioned change (next value) table

end Positioned

/-! ## The cells asked through a map -/

section Cells

variable {Claim Message Other Seed : Type}

/-- The cell of a claim at values heard, asked at the values through a map. -/
def cellAt (change : Message → Other) (key : Claim × List Message) : Claim × List Other :=
  (key.1, key.2.map change)

/-- Through a one-to-one map, distinct cells are asked at distinct cells. -/
theorem cellAt_injective {change : Message → Other} (injective : Function.Injective change) :
    Function.Injective (cellAt (Claim := Claim) change) := by
  rintro ⟨claim, heard⟩ ⟨claim', heard'⟩ same
  simp only [cellAt, Prod.mk.injEq] at same
  obtain ⟨rfl, same⟩ := same
  rw [List.map_injective_iff.mpr injective same]

/-- The cells of values heard asked at the cells of the values through a map, beside a player's
own draws. -/
def cellLens (change : Message → Other) :
    PFunctor.Lens (unifSpec + Cells Claim Message Seed).toPFunctor
      (unifSpec + Cells Claim Other Seed).toPFunctor :=
  RandomOracleRouting.relabelLens (cellAt change) fun _ => Equiv.refl Seed

/-- A cell asked through the map is the cell at the values through the map. -/
theorem cellQuery_cellLens (change : Message → Other) (claim : Claim) (before : List Message) :
    (cellQuery (Seed := Seed) claim before).mapLens (cellLens change) =
      cellQuery claim (before.map change) := by
  unfold cellQuery
  rw [mapLens_liftM_query]
  exact id_map _

/-- A player of state restoration that gives values through a map: it asks each cell at the
values through the map, and gives the values through the map. -/
def renamedPlayer {Answer : Type} (change : Message → Other)
    (player : Unit → OracleComp (unifSpec + Cells Claim Message Seed)
      (Claim × List Message × Answer)) :
    Unit → OracleComp (unifSpec + Cells Claim Other Seed) (Claim × List Other × Answer) :=
  fun input => (fun given => (given.1, given.2.1.map change, given.2.2)) <$>
    (player input).mapLens (cellLens change)

variable {CoinType : Type} {Coin : CoinType → Type} {Transcript Later Answer : Type}

/-- **The experiment of a renamed player.** Along hearing processes that hear alike through a
map, with verdicts that agree on what is carried, the experiment of the renamed player is the
experiment of the player with its cells asked through the map. -/
theorem restorationExperiment_renamed [∀ type, SampleableType (Coin type)]
    (drawing : Drawing CoinType Coin) {change : Message → Other} {carry : Transcript → Later}
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    (hearing' : Claim → Hearing Other CoinType Coin Later)
    (along : ∀ claim, Hearing.Along change carry (hearing claim) (hearing' claim))
    (wins : Claim → Path Message CoinType Coin → Transcript → Answer → Bool)
    (wins' : Claim → Path Other CoinType Coin → Later → Answer → Bool)
    (same : ∀ claim path transcript answer,
      wins' claim (path.map (Path.Step.map change)) (carry transcript) answer =
        wins claim path transcript answer)
    (player : Unit → OracleComp (unifSpec + Cells Claim Message drawing.Seed)
      (Claim × List Message × Answer)) :
    restorationExperiment drawing hearing' wins' (renamedPlayer change player) =
      (restorationExperiment drawing hearing wins player).mapLens (cellLens change) := by
  simp only [restorationExperiment, renamedPlayer, mapLens_bind, bind_map_left, mapLens_pure]
  refine bind_congr fun given => ?_
  rw [mapLens_eq_simulateQ, simulateQ_replay]
  simp only [← mapLens_eq_simulateQ, cellQuery_cellLens]
  rw [show ([] : List Other) = ([] : List Message).map change from rfl,
    replay_along drawing.draw (cellQuery given.1) given.2.1 (along given.1) [], bind_map_left]
  refine bind_congr fun replayed => ?_
  rcases replayed with _ | ⟨path, transcript⟩ <;> simp [same]

/-- A run against the random oracle of an experiment whose cells are asked through a one-to-one
map gives true with the chance that the experiment gives it. -/
theorem prEvent_randomOracleLoggedRun_cellLens [DecidableEq Claim] [DecidableEq Message]
    [DecidableEq Other] [SampleableType Seed] {change : Message → Other}
    (injective : Function.Injective change)
    (experiment : OracleComp (unifSpec + Cells Claim Message Seed) Bool) :
    Pr{let run ← randomOracleLoggedRun (experiment.mapLens (cellLens change))}[run.1.1 = true] =
      Pr{let run ← randomOracleLoggedRun experiment}[run.1.1 = true] := by
  have project : ∀ {Key : Type} [DecidableEq Key]
      (computation : OracleComp (unifSpec + Cells Claim Key Seed) Bool),
      Pr{let run ← randomOracleLoggedRun computation}[run.1.1 = true] =
        Pr{let won ← (simulateQ (Cells Claim Key Seed).romImpl computation).run' ∅}[
          won = true] := by
    intro Key _ computation
    rw [StateT.run'_eq, ← randomOracleLoggedRun_project, prEvent_map, prEvent_map]
  rw [project, project]
  exact (RandomOracleRouting.evalDistEq_run'_relabel (hs := Cells Claim Message Seed)
    (hs' := Cells Claim Other Seed) (cellAt change) (cellAt_injective injective)
    (fun _ => Equiv.refl Seed) experiment).prEvent_eq fun won => won = true

end Cells

/-! ## The advantage in the ideal game -/

section Route

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {Claim View Output : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)] {Com Payload : Label → Type}
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]

/-- The advantage in the ideal game of an interaction at names is the chance that the
experiment of the player gives true against the random oracle. -/
theorem NamedInteraction.idealGame_advantage
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop)
    (player : (names.idealGame Com read drawing valid).Player) :
    (names.idealGame Com read drawing valid).advantage player =
      Pr{let run ← randomOracleLoggedRun (restorationExperiment drawing
        (names.acceptance.ideal Com read).hearing
        ((names.acceptance.ideal Com read).wins (fun claim (_ : Unit) => valid claim)
          (fun _ (_ : Unit) => True) fun _ _ _ _ => some ()) player)}[run.1.1 = true] :=
  Interaction.stateRestoration_advantage _ _ _ _ _ player

end Route

end

end Demonstrandum
