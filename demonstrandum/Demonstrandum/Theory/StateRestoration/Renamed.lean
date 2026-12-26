module

public import Demonstrandum.Theory.Interaction.Along
public import Demonstrandum.Theory.StateRestoration.TableRuns
public import VCVio.OracleComp.QueryTracking.RandomOracle.RoutingRelabel

/-!
# The cells of a game asked through a map

The cells of a game asked at the values through a one-to-one map (`cellLens`) are a random oracle as
the cells of the game are (`prEvent_randomOracleLoggedRun_cellLens`). So a player of state
restoration that asks and gives values through the map (`renamedPlayer`) has the experiment of the
player with its cells asked through the map (`restorationExperiment_renamed`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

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

end

end Demonstrandum
