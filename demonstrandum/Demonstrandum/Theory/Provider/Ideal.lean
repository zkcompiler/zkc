module

public import Demonstrandum.Theory.Provider
public import Demonstrandum.Theory.Oracle.Salt
public import Demonstrandum.Theory.Oracle.Served
public import Demonstrandum.Theory.StateRestoration.TableRuns
public import VCVio.OracleComp.QueryTracking.RandomOracle.RoutingRelabel

/-!
# The ideal games of two readings of payloads

A provider's ideal game hears its own payloads and reads them by its own read, and a
description's ideal game hears the description's payloads and reads them by the description's
read. Two interactions whose hearing processes at salted payloads hear alike through a
one-to-one map of heard values, and whose ideal interactions accept together at the transcripts
carried, have a route between their ideal games with no loss
(`NamedInteraction.alongRoute`): the built player asks each cell at the values heard through
the map and gives the values heard through the map. So evidence at the second game is evidence
at the first.

Two routes are of this one. A map of salted payloads that is one-to-one at each label, and
whose payloads read as the payloads before it, routes the ideal game of an interaction at the
first payloads to the one at the second (`NamedInteraction.relabelRoute`). The map need not be
onto, and the salts of the two games need not be the same: a provider whose payloads hold more
than the description's (a tree padded beyond the length of its vector) has the map that keeps
its whole salted payload as the salt of the description's payload (`Provider.payloadRoute`),
which is one-to-one whatever the payload map is. That map is given at every label.

A provider that serves some labels only is a provider of the interaction at those labels
(`NamedInteraction.served`). A map of its payloads to the interaction's payloads at the served
labels, whose images read as the provider reads, routes its ideal game to the interaction's own
ideal game at the interaction's own read (`Provider.servedRoute`), salted with the provider's
whole salted payload where a label is served: the handle at a served label is heard at the
label, and a query at a label that is not served is a refusal of the restriction. Nothing is
asked at a label that is not served, so a label whose payloads are none needs nothing.

The proof is a coupling of the two runs. Two hearing processes that hear alike through a map
of heard values (`Hearing.Along`) draw the same coins at a block and replay the values heard
through the map as they replay the values themselves (`replay_along`); a hearing process at
names positioned at handles and at the handles through a map hear alike
(`Hearing.along_positioned`), and so do the restriction positioned at handles of served labels
and the interaction positioned at the handles carried to their labels
(`Hearing.along_positioned_served`). The cells of the second game, asked at the values through
a one-to-one map, are a random oracle as the cells of the first are
(`OracleComp.RandomOracleRouting.evalDistEq_run'_relabel`).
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

/-- A hearing process at names read at the served labels and positioned at handles there, and
the process positioned at the handles carried to their labels through a map, hear alike through
the map, and the transcript of the second keeps the handles carried. -/
theorem Hearing.along_positioned_served (serves : Label → Prop) {Handle : Served serves → Type}
    {Other : Label → Type} (change : ∀ label, Handle label → Other label.1) :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    (table : Handles (Served serves) Handle) →
    Hearing.Along (fun message => Heard.ofServed serves (Heard.mapHandle change message))
      (fun transcript =>
        (transcript.1, Handles.ofServed serves (Handles.mapHandle change transcript.2)))
      ((hearing.reading fun heard => some (Heard.ofServed serves heard)).positioned table)
      (hearing.positioned (Handles.ofServed serves (Handles.mapHandle change table)))
  | .done view, table => .done (view, table)
  | .reject, _ => .reject
  | .hear next, table => .hear fun message => by
    have inner := Hearing.along_positioned_served serves change
      (next (Heard.ofServed serves (message.named table.length))) (table ++ Heard.handles [message])
    rw [Handles.mapHandle_append, Handles.ofServed_append, ← Heard.handles_mapHandle,
      ← Heard.handles_ofServed] at inner
    rwa [Heard.named_ofServed, Heard.named_mapHandle, Handles.length_ofServed,
      Handles.length_mapHandle]
  | .coin type next, table => .coin type fun value =>
    Hearing.along_positioned_served serves change (next value) table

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

/-! ## The route between two ideal games -/

section Route

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {Claim View Output : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)] {Com Payload Com' Payload' : Label → Type}
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ label, DecidableEq (Com' label)] [∀ label, DecidableEq (Payload' label)]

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

/-- **The route between two ideal games that hear alike.** Two interactions at names whose
hearing processes at salted payloads hear alike through a one-to-one map of heard values, and
whose ideal interactions accept together at the transcripts carried: every player of the ideal
game of the first is carried to the renamed player of the ideal game of the second, which asks
as many cells, with no loss. -/
noncomputable def NamedInteraction.alongRoute {Label' : Type} [DecidableEq Label']
    {Position' Reply' : Label' → Type} {View' Output' : Type} {Com' Payload' : Label' → Type}
    [∀ label, DecidableEq (Com' label)] [∀ label, DecidableEq (Payload' label)]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (names' : NamedInteraction Plain Label' CoinType Coin Position' Reply' Claim View' Output')
    (read : (label : Label) → Payload label → Position label → Reply label)
    (read' : (label : Label') → Payload' label → Position' label → Reply' label)
    (change : Heard Plain Label (Salted Com Payload) → Heard Plain Label' (Salted Com' Payload'))
    (injective : Function.Injective change)
    (carry : View × Handles Label (Salted Com Payload) →
      View' × Handles Label' (Salted Com' Payload'))
    (along : ∀ claim, Hearing.Along change carry ((names.hearing claim).positioned [])
      ((names'.hearing claim).positioned []))
    (accepts : ∀ claim transcript,
      (names'.acceptance.ideal Com' read').accepts claim (carry transcript) () ↔
        (names.acceptance.ideal Com read).accepts claim transcript ())
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) :
    Route (names.idealGame Com read drawing valid) [names'.idealGame Com' read' drawing valid] :=
  Route.added
    { build := renamedPlayer change
      counts := fun budget => budget
      within := fun budget player held input entry member => by
        change entry ∈ (cells, Sum.isRight) :: ([] : List (Quod.Datum.Key × (_ → Bool))).map _
          at member
        rcases member with _ | ⟨_, ⟨⟩⟩
        have bounded := held input _ (List.mem_singleton_self _)
        refine (isQueryBoundP_map_iff _ _ _).mpr
          (IsQueryBoundP.mapLens (cellLens change) ?_)
        refine (isQueryBoundP_congr_pred fun asked => ?_).mp bounded
        rcases asked with _ | _ <;> rfl }
    (fun _ => 0)
    (fun _ player _ => by
      rw [add_zero]
      refine le_of_eq ?_
      rw [NamedInteraction.idealGame_advantage, NamedInteraction.idealGame_advantage]
      erw [restorationExperiment_renamed drawing _ _ along _ _
        (fun claim path transcript answer => ?_) player]
      · exact (prEvent_randomOracleLoggedRun_cellLens injective _).symm
      · simp only [Interaction.wins]
        congr 1
        exact propext (and_congr_left' (accepts claim transcript)))

/-- **The route between two ideal games of one interaction.** A map of salted payloads that is
one-to-one at each label, and whose payloads read as the payloads before it, carries every
player of the ideal game at the first payloads to the renamed player of the ideal game at the
second, which asks as many cells, with no loss. -/
noncomputable def NamedInteraction.relabelRoute
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Com Payload label → Salted Com' Payload' label)
    (injective : ∀ label, Function.Injective (change label))
    (commutes : ∀ label handle position,
      read' label (change label handle).2 position = read label handle.2 position)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) :
    Route (names.idealGame Com read drawing valid) [names.idealGame Com' read' drawing valid] :=
  names.alongRoute names read read' (Heard.mapHandle change) (Heard.mapHandle_injective injective)
    (fun transcript => (transcript.1, Handles.mapHandle change transcript.2))
    (fun claim => Hearing.along_positioned change (names.hearing claim) [])
    (fun claim transcript => names.acceptance.accepts_ideal_mapHandle read read' change commutes
      claim transcript.1 transcript.2 ())
    drawing valid

/-- **The route from a provider's ideal game to an ideal game at other payloads.** A map of the
provider's payloads whose images read as the provider reads routes its ideal game, with no
loss, to the ideal game at those payloads salted with the provider's whole salted payload; the
map need be neither one-to-one nor onto, so a payload that the provider pads beyond the
other's length is kept in the salt. -/
noncomputable def Provider.payloadRoute {ι : Type} {prim : OracleSpec.{0, 0} ι}
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (payload : ∀ label, Payload label → Payload' label)
    (commutes : ∀ label held position, read' label (payload label held) position =
      P.read label held position)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) :
    Route (P.ideal names drawing valid)
      [names.idealGame (Salted Com Payload) read' drawing valid] :=
  names.relabelRoute P.read read' (fun label handle => (handle, payload label handle.2))
    (fun _ _ _ same => congrArg Prod.fst same)
    (fun label handle position => commutes label handle.2 position) drawing valid

/-- The salt of a label at the ideal game of an interaction whose served labels a provider
serves: the provider's whole salted payload at the label, where it is served. -/
abbrev ServedSalt (serves : Label → Prop) (Com Payload : Served serves → Type) : Label → Type :=
  fun label => (served : serves label) → Salted Com Payload ⟨label, served⟩

/-- **The route from a provider at the served labels to the interaction's own ideal game.** A
map of the provider's payloads to the interaction's payloads at their labels, whose images read
as the provider reads, routes the provider's ideal game of the interaction at the served labels,
with no loss, to the ideal game of the interaction itself at the interaction's own reading,
salted with the provider's whole salted payload. Nothing is asked at a label that is not
served, and nothing about the interaction's hearing: a label that is not served is where the
interaction at the served labels refuses. -/
noncomputable def Provider.servedRoute {ι : Type} {prim : OracleSpec.{0, 0} ι}
    (serves : Label → Prop) [DecidablePred serves] {Kept Held : Served serves → Type}
    [∀ label, DecidableEq (Kept label)] [∀ label, DecidableEq (Held label)]
    (P : Provider prim Plain (Served serves) CoinType Coin (fun label => Position label.1)
      (fun label => Reply label.1) Kept Held)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (payload : ∀ label, Held label → Payload' label.1)
    (commutes : ∀ label held position, read' label.1 (payload label held) position =
      P.read label held position)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) :
    Route (P.ideal (names.served serves) drawing valid)
      [names.idealGame (ServedSalt serves Kept Held) read' drawing valid] :=
  let change : ∀ label, Salted Kept Held label → Salted (ServedSalt serves Kept Held) Payload'
      label.1 := fun label handle => (fun _ => handle, payload label handle.2)
  (names.served serves).alongRoute names P.read read'
    (fun message => Heard.ofServed serves (Heard.mapHandle change message))
    (fun _ _ same => Heard.mapHandle_injective
      (fun label _ _ equal => congrFun (congrArg Prod.fst equal) label.2)
      (Heard.ofServed_injective serves same))
    (fun transcript =>
      (transcript.1, Handles.ofServed serves (Handles.mapHandle change transcript.2)))
    (fun claim => Hearing.along_positioned_served serves change (names.hearing claim) [])
    (fun claim transcript => by
      rw [NamedInteraction.served_acceptance]
      exact names.acceptance.accepts_ideal_served serves P.read read' change
        (fun label handle position => commutes label handle.2 position) claim transcript.1
        transcript.2 ())
    drawing valid

end Route

end

end Demonstrandum
