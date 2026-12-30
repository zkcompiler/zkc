module

public import Demonstrandum.Theory.StateRestoration

/-!
# The world of a game with a table, step by step

The world of a game with a table (`tableWorld`) answers a query of the other oracles by their
world, with the table as it was, and a key by a step of the table drawn as it is asked, with the
other oracles' state taking note of the key. A player's own draws under that world are the draws,
and leave its state as it was.

A step of a table drawn as it is asked moves through a map of tables that reads, at a key of the
second table, the entry of the first at a key, and stores there what is stored at that key
(`randomOracle_run_map`): so a table under other names for its cells is the table.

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

end

end Demonstrandum
