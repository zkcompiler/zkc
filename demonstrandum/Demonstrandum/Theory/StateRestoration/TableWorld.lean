module

public import Demonstrandum.Theory.StateRestoration
public import PolyFun.Control.Monad.Hom
import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Theory.StateRestoration.Replay

/-!
# The world of a game with a table, step by step

The world of a game with a table (`tableWorld`) answers a query of the other oracles by their
world, with the table as it was, and a key by a step of the table drawn as it is asked, with the
other oracles' state taking note of the key. A player's own draws under that world are the draws,
and leave its state as it was.

A step of a table drawn as it is asked moves through a map of tables that reads, at a key of the
second table, the entry of the first at a key, and stores there what is stored at that key
(`randomOracle_run_map`): so a table under other names for its cells is the table. A cell that the
table holds is answered from it (`randomOracle_run_held`).

Where a key is not noted, a cell is the table's beside a state that it keeps (`besideState`,
`tableWorld_cell`), so a replay in the world is the replay over the table alone
(`replay_tableWorld`), and the advantage in a game of state restoration is read after the player's
play: the heard values are replayed over the table that it left
(`stateRestoration_advantage`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {K K' Seed : Type} [SampleableType Seed]

/-- A step of a lazily sampled table commutes with a map of caches that reads, at the key
`key'`, the entry at `key`, and that stores there what is stored at `key`. -/
theorem randomOracle_run_map [DecidableEq K] [DecidableEq K']
    (project : (Table K Seed).QueryCache → (Table K' Seed).QueryCache)
    (key : K) (key' : K') (reads : ∀ cache, project cache key' = cache key)
    (stores : ∀ cache seed, project (cache.cacheQuery key seed) =
      (project cache).cacheQuery key' seed)
    (cache : (Table K Seed).QueryCache) :
    Prod.map id project <$> ((Table K Seed).randomOracle key).run cache =
      ((Table K' Seed).randomOracle key').run (project cache) := by
  rw [randomOracle.run_eq, randomOracle.run_eq, reads]
  cases cache key with
  | none => simp [stores]
  | some seed => simp

variable [DecidableEq K] {κ σ : Type} {others : OracleSpec.{0, 0} κ}

/-- A query of the other oracles in the world of a game with a table: the world's answer,
with the table as it was. -/
theorem tableWorld_run_inl (world : QueryImpl others (StateT σ ProbComp)) (noted : K → σ → σ)
    (asked : κ) (state : σ) (table : (Table K Seed).QueryCache) :
    (tableWorld world noted (.inl asked)).run (state, table) =
      (fun reply => (reply.1, (reply.2, table))) <$> (world asked).run state := by
  simp [tableWorld, map_eq_bind_pure_comp]

/-- A cell in the world of a game with a table: the table's step, with the other oracles'
state taking note of the key. -/
theorem tableWorld_run_inr (world : QueryImpl others (StateT σ ProbComp)) (noted : K → σ → σ)
    (key : K) (state : σ) (table : (Table K Seed).QueryCache) :
    (tableWorld world noted (.inr key)).run (state, table) =
      (fun drawn => (drawn.1, (noted key state, drawn.2))) <$>
        ((Table K Seed).randomOracle key).run table := by
  simp [tableWorld, map_eq_bind_pure_comp]

/-- A player's own draws, lifted to the oracles of a game with a table whose world is beside
the draws, are the draws themselves: the state is left as it was. -/
theorem simulateQ_tableWorld_liftComp {rest : OracleSpec.{0, 0} κ}
    (world : QueryImpl rest (StateT σ ProbComp)) (noted : K → σ → σ) {α : Type}
    (draws : ProbComp α) (state : σ × (Table K Seed).QueryCache) :
    (simulateQ (tableWorld (drawsAnd world) noted)
      (liftComp draws ((unifSpec + rest) + Table K Seed))).run state =
      (fun value => (value, state)) <$> draws := by
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun asked state => ?_) draws state
  obtain ⟨state, table⟩ := state
  rw [liftComp_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  change (simulateQ (tableWorld (drawsAnd world) noted)
    (liftM (((unifSpec + rest) + Table K Seed).query (.inl (.inl asked))))).run (state, table) = _
  rw [simulateQ_spec_query, tableWorld_run_inl]
  simp [drawsAnd, map_eq_bind_pure_comp]

/-- A player's own draws, lifted to the oracles of a game with a table whose other oracles are
those draws alone, are the draws themselves: the state is left as it was. -/
theorem simulateQ_tableWorld_ownDraws_liftComp (noted : K → Unit → Unit) {α : Type}
    (draws : ProbComp α) (state : Unit × (Table K Seed).QueryCache) :
    (simulateQ (tableWorld ownDraws noted) (liftComp draws (unifSpec + Table K Seed))).run state =
      (fun value => (value, state)) <$> draws := by
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun asked state => ?_) draws state
  obtain ⟨state, table⟩ := state
  rw [liftComp_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  change (simulateQ (tableWorld ownDraws noted)
    (liftM ((unifSpec + Table K Seed).query (.inl asked)))).run (state, table) = _
  rw [simulateQ_spec_query, tableWorld_run_inl]
  simp [ownDraws, map_eq_bind_pure_comp]

/-! ## A cell that the table holds -/

/-- A cell that a table holds is answered from it, and the table is kept. -/
theorem randomOracle_run_held {K Seed : Type} [DecidableEq K] [SampleableType Seed] {key : K}
    {table : (Table K Seed).QueryCache} {seed : Seed} (held : table key = some seed) :
    ((Table K Seed).randomOracle key).run table = pure (seed, table) := by
  rw [randomOracle.run_eq]
  simp only [held]

/-! ## A world that keeps another state beside the table -/

/-- A computation over a table, run beside another state that it keeps. -/
def besideState {σ C : Type} : StateT C ProbComp →ᵐ StateT (σ × C) ProbComp where
  toFun _ computation := StateT.mk fun state =>
    (fun result => (result.1, (state.1, result.2))) <$> computation.run state.2
  toFun_pure' value := StateT.ext fun state => by simp
  toFun_bind' first rest := StateT.ext fun state => by simp

/-- A computation run beside another state is its run, with the other state as it was. -/
theorem besideState_run {σ C α : Type} (computation : StateT C ProbComp α) (state : σ × C) :
    (besideState computation).run state =
      (fun result => (result.1, (state.1, result.2))) <$> computation.run state.2 := by rfl

section Beside

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Claim : Type}
  [DecidableEq Claim] [DecidableEq Message] {Seed : Type} [SampleableType Seed]

/-- A cell of a game with a table, at a key that is not noted, is the cell of the table beside the
state of the other oracles. -/
theorem tableWorld_cell {K κ σ : Type} [DecidableEq K] {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp)) (key : K) :
    tableWorld (Seed := Seed) world (fun _ (state : σ) => state) (.inr key) =
      besideState ((Table K Seed).randomOracle key) :=
  StateT.ext fun state => by simp [tableWorld, besideState_run]

/-- The replay of a game with a table, whose world keeps another state beside the table, is
the replay over the table alone, and keeps the other state. -/
theorem replay_tableWorld {κ σ : Type} {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (state : σ) (cache : (Cells Claim Message Seed).QueryCache) :
    (replay draw (fun before => tableWorld world (fun _ (state : σ) => state)
        (.inr (claim, before))) hearing before heard).run (state, cache) =
      (fun result => (result.1, (state, result.2))) <$>
        (replay draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
          hearing before heard).run cache := by
  simp only [tableWorld_cell, ← replay_mmap besideState, besideState_run]

/-- The advantage in a game of state restoration: after the player's play, the heard values
are replayed over the table that the play left, and the verdict is read at the state of the
other oracles as the play left it. -/
theorem stateRestoration_advantage [∀ type, SampleableType (Coin type)]
    (drawing : Drawing CoinType Coin) (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ)
    (player : Unit → OracleComp (others + Cells Claim Message drawing.Seed)
      (Claim × List Message × Answer)) :
    (stateRestoration drawing hearing others world initial classes won noted).advantage player =
      Pr{let outcome ← (simulateQ (tableWorld world noted) (player ())).run (initial, ∅) >>=
        fun played =>
          (replay drawing.draw
            (fun before => (Cells Claim Message drawing.Seed).randomOracle (played.1.1, before))
            (hearing played.1.1) [] played.1.2.1).run' played.2.2 >>= fun replayed =>
          replayed.elim (pure false) fun found =>
            (won played.2.1 played.1.1 found.1 found.2 played.1.2.2).run'
              played.2.1}[outcome = true] := by
  simp only [stateRestoration, stateRestorationAt]
  rw [Game.search_advantage]
  congr 2
  refine bind_congr fun played => ?_
  obtain ⟨given, state, cache⟩ := played
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, id, map_bind]
  rw [replay_tableWorld world drawing.draw given.1 (hearing given.1) [] given.2.1 state cache]
  simp only [bind_map_left]
  refine bind_congr fun result => ?_
  rcases result with ⟨_ | ⟨path, transcript⟩, cache⟩
  · simp
  · simp

end Beside

end

end Demonstrandum
