module

public import Demonstrandum.Theory.Line
import Demonstrandum.Theory.Route.Carried
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import Demonstrandum.Theory.Route

/-!
# The route of a line

A player of the non-interactive game of a line wins no more often than the player built
from it wins state restoration, and the built player asks no more cells than the given one
asks strings. The table of strings at the lines of keys is the table of cells, since two
keys have two lines; a string that is no line is never asked by the referee.

The built player answers a string that is no line from a table of its own, which it fills by
draws of its own. So the law is of games whose other oracles are a world beside a player's
own draws, with classes that count no draw: a world that answers a draw otherwise, or takes
note of one, tells the built player from the given one, and a class that counts draws counts
the built player's.

The proof carries the non-interactive game onto state restoration (`play_translated`). The
state of state restoration, beside the built player's own table, is carried onto the state of
the non-interactive game by merging the two tables (`Line.merge`): at a line, the cell of what
it reads as; at a string that is no line, the built player's own entry. A query of the
player, translated and run in state restoration, is the query in the non-interactive game at
the merged table, and so is a cell that the referee asks. The two winning probabilities are
then equal.

The lemmas on tables are general: a step of a lazily sampled table under a map of caches, a
step of the world of a game with a table, a player's own draws under that world, and a replay
as the simulation of the replay that asks a table keyed by the values heard so far.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

section Tables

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

end Tables

section Replay

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type}

/-- A replay asks its cells through a handler: it is the simulation, under the handler that
gives each cell, of the replay that asks a table of seeds keyed by the values heard before a
block. -/
theorem replay_eq_simulateQ {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message) :
    replay draw cell hearing before heard =
      simulateQ (⟨cell⟩ : QueryImpl (Table (List Message) Seed) m)
        (replay draw (fun before => (liftM ((Table (List Message) Seed).query before) :
          OracleComp (Table (List Message) Seed) Seed)) hearing before heard) := by
  induction heard generalizing hearing before with
  | nil =>
    cases hearing with
    | coin type next =>
      simp only [replay, settle, simulateQ_bind, simulateQ_map, simulateQ_spec_query]
      refine bind_congr fun drawn => ?_
      rcases drawn with _ | ⟨coins, _ | _ | _ | _⟩ <;> simp
    | _ => simp [replay, settle]
  | cons message heard ih =>
    cases hearing with
    | coin type next =>
      simp only [replay, settle, simulateQ_bind, simulateQ_map, simulateQ_spec_query]
      refine bind_congr fun drawn => ?_
      rcases drawn with _ | ⟨coins, _ | _ | _ | _⟩ <;> simp [ih]
    | _ => simp [replay, settle, ih]

end Replay

namespace Line

variable {Message Claim Bytes Seed : Type}

/-- The table of strings that a table of cells and a table of other strings make together:
at a line, the cell of what it reads as; at a string that is no line, the other table's
entry. -/
def merge (line : Line Claim Message Bytes) (cells : (Cells Claim Message Seed).QueryCache)
    (own : (Table Bytes Seed).QueryCache) : (Table Bytes Seed).QueryCache :=
  QueryCache.ofFn fun bytes =>
    match line.read bytes with
    | some key => cells key
    | none => own bytes

/-- At a line, the merged table has the cell of what the line reads as. -/
theorem merge_apply_of_read (line : Line Claim Message Bytes)
    (cells : (Cells Claim Message Seed).QueryCache) (own : (Table Bytes Seed).QueryCache)
    {bytes : Bytes} {key : Claim × List Message} (reads : line.read bytes = some key) :
    line.merge cells own bytes = cells key := by
  simp [merge, QueryCache.ofFn, reads]

/-- At a string that is no line, the merged table has the other table's entry. -/
theorem merge_apply_of_read_none (line : Line Claim Message Bytes)
    (cells : (Cells Claim Message Seed).QueryCache) (own : (Table Bytes Seed).QueryCache)
    {bytes : Bytes} (reads : line.read bytes = none) :
    line.merge cells own bytes = own bytes := by
  simp [merge, QueryCache.ofFn, reads]

/-- Two empty tables merge to the empty table. -/
theorem merge_empty (line : Line Claim Message Bytes) :
    line.merge (∅ : (Cells Claim Message Seed).QueryCache) ∅ = ∅ := by
  refine QueryCache.ext fun bytes => ?_
  cases reads : line.read bytes with
  | none => simp [line.merge_apply_of_read_none _ _ reads]
  | some key => simp [line.merge_apply_of_read _ _ reads]

variable [DecidableEq Bytes]

/-- An entry stored in the other table at a string that is no line is stored in the merged
table there. -/
theorem merge_cacheQuery_own (line : Line Claim Message Bytes)
    (cells : (Cells Claim Message Seed).QueryCache) (own : (Table Bytes Seed).QueryCache)
    {bytes : Bytes} (reads : line.read bytes = none) (seed : Seed) :
    line.merge cells (own.cacheQuery bytes seed) =
      (line.merge cells own).cacheQuery bytes seed := by
  refine QueryCache.ext fun other => ?_
  cases readsOther : line.read other with
  | none =>
    by_cases same : other = bytes
    · subst same
      simp [line.merge_apply_of_read_none _ _ readsOther]
    · simp [line.merge_apply_of_read_none _ _ readsOther, same]
  | some key =>
    have apart : other ≠ bytes := by
      rintro rfl
      simp [reads] at readsOther
    simp [line.merge_apply_of_read _ _ readsOther, apart]

/-- A cell stored in the table of cells is stored in the merged table at its line. -/
theorem merge_cacheQuery_cells [DecidableEq Claim] [DecidableEq Message] (line : Line Claim Message Bytes)
    (cells : (Cells Claim Message Seed).QueryCache) (own : (Table Bytes Seed).QueryCache)
    (key : Claim × List Message) (seed : Seed) :
    line.merge (cells.cacheQuery key seed) own =
      (line.merge cells own).cacheQuery (line.write key) seed := by
  refine QueryCache.ext fun bytes => ?_
  cases reads : line.read bytes with
  | none =>
    have apart : bytes ≠ line.write key := by
      rintro rfl
      simp [line.read_write] at reads
    simp [line.merge_apply_of_read_none _ _ reads, apart]
  | some other =>
    by_cases same : other = key
    · subst same
      obtain rfl := line.write_read _ _ reads
      simp [line.merge_apply_of_read _ _ reads]
    · have apart : bytes ≠ line.write key := by
        rintro rfl
        simp [line.read_write] at reads
        exact same reads.symm
      simp [line.merge_apply_of_read _ _ reads, apart, same]

variable [SampleableType Seed] {κ σ : Type} {rest : OracleSpec.{0, 0} κ}

/-- The handler at a string that is no line: a step of the built player's own table. -/
theorem handler_run_of_read_none (line : Line Claim Message Bytes) {bytes : Bytes}
    (reads : line.read bytes = none) (own : (Table Bytes Seed).QueryCache) :
    (line.handler (rest := rest) (.inr bytes)).run own =
      liftComp (((Table Bytes Seed).randomOracle bytes).run own)
        ((unifSpec + rest) + Cells Claim Message Seed) := by
  simp [Line.handler, reads]

/-- A query of the player, translated by the handler, asks at most one query counted in a class
of state restoration where the query is counted in the matching class of the non-interactive
game, and none where it is not: the class of state restoration counts no draw, counts a query
of the other oracles only where the matching class does, and counts a cell only where the
matching class counts a line of it. -/
theorem handler_isQueryBoundP (line : Line Claim Message Bytes)
    (counted : (ℕ ⊕ κ) ⊕ Bytes → Bool) (counts : (ℕ ⊕ κ) ⊕ (Claim × List Message) → Bool)
    (draws : ∀ bound, counts (.inl (.inl bound)) = false)
    (others : ∀ asked, counts (.inl asked) = true → counted (.inl asked) = true)
    (cellsAt : ∀ bytes key, line.read bytes = some key → counts (.inr key) = true →
      counted (.inr bytes) = true)
    (asked : (ℕ ⊕ κ) ⊕ Bytes) (own : (Table Bytes Seed).QueryCache) :
    ((line.handler (rest := rest) asked).run own).IsQueryBoundP
      (fun index => counts index = true) (if counted asked then 1 else 0) := by
  rcases asked with asked | bytes
  · simp [Line.handler]
    intro countedHere
    simp [others asked countedHere]
  · cases reads : line.read bytes with
    | none =>
      rw [line.handler_run_of_read_none reads, liftComp_def]
      refine (isQueryBoundP_simulateQ_zero _ fun drawn => ?_).mono (Nat.zero_le _)
      change IsQueryBoundP (liftM (((unifSpec + rest) + Cells Claim Message Seed).query
        (.inl (.inl drawn)))) _ 0
      simp [draws]
    | some key =>
      simp [Line.handler, reads]
      intro countedHere
      simp [cellsAt bytes key reads countedHere]

variable [DecidableEq Claim] [DecidableEq Message]

/-- A query of the player, translated by the handler and run in the world of state
restoration, is the query in the world of the non-interactive game at the merged table. -/
theorem run_handler_merge (line : Line Claim Message Bytes)
    (world : QueryImpl rest (StateT σ ProbComp)) (noted : Claim × List Message → σ → σ)
    (asked : (ℕ ⊕ κ) ⊕ Bytes) (own : (Table Bytes Seed).QueryCache) (state : σ)
    (cells : (Cells Claim Message Seed).QueryCache) :
    (fun result => (result.1.1, (result.2.1, line.merge result.2.2 result.1.2))) <$>
        (simulateQ (tableWorld (drawsAnd world) noted)
          ((line.handler asked).run own)).run (state, cells) =
      (tableWorld (drawsAnd world) (fun bytes state =>
        match line.read bytes with
        | some key => noted key state
        | none => state) asked).run (state, line.merge cells own) := by
  rcases asked with asked | bytes
  · simp [Line.handler]
    rw [tableWorld_run_inl, tableWorld_run_inl]
    simp [Functor.map_map]
  · cases reads : line.read bytes with
    | none =>
      simp only [line.handler_run_of_read_none reads, simulateQ_tableWorld_liftComp,
        tableWorld_run_inr, reads]
      rw [← randomOracle_run_map (line.merge cells) bytes bytes
        (fun own => line.merge_apply_of_read_none _ _ reads)
        (fun own seed => line.merge_cacheQuery_own _ _ reads seed)]
      simp [Functor.map_map]
    | some key =>
      simp [Line.handler, reads]
      rw [tableWorld_run_inr, tableWorld_run_inr, ← randomOracle_run_map
        (fun cells => line.merge cells own) key bytes
        (fun cells => line.merge_apply_of_read _ _ reads)
        (fun cells seed => by rw [line.merge_cacheQuery_cells, line.write_read _ _ reads])]
      simp only [Functor.map_map, reads]
      rfl

/-- A replay that asks the cells at the lines of the keys, from the merged table, is the
replay that asks the cells themselves, from the table of cells, with its final table merged
with the same other table. -/
theorem replay_run_merge (line : Line Claim Message Bytes) {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp)) {CoinType : Type} {Coin : CoinType → Type}
    {Transcript : Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (hearing : Hearing Message CoinType Coin Transcript) (claim : Claim)
    (before heard : List Message) (own : (Table Bytes Seed).QueryCache) (state : σ)
    (cells : (Cells Claim Message Seed).QueryCache) :
    (replay draw (fun before => tableWorld (K := Bytes) world (fun _ state => state)
        (.inr (line.write (claim, before)))) hearing before heard).run
        (state, line.merge cells own) =
      Prod.map id (fun restored => (restored.1, line.merge restored.2 own)) <$>
        (replay draw (fun before => tableWorld (K := Claim × List Message) world
          (fun _ state => state) (.inr (claim, before))) hearing before heard).run
          (state, cells) := by
  rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := fun before => tableWorld
    (K := Claim × List Message) world (fun _ state => state) (.inr (claim, before))),
    map_run_simulateQ_eq_of_query_map_eq]
  rintro before ⟨state, cells⟩
  change Prod.map id _ <$> (tableWorld (K := Claim × List Message) world (fun _ state => state)
    (.inr (claim, before))).run (state, cells) = (tableWorld (K := Bytes) world
      (fun _ state => state) (.inr (line.write (claim, before)))).run (state, line.merge cells own)
  rw [tableWorld_run_inr, tableWorld_run_inr, ← randomOracle_run_map
    (fun cells => line.merge cells own) (claim, before) (line.write (claim, before))
    (fun cells => line.merge_apply_of_read _ _ (line.read_write _))
    (fun cells seed => line.merge_cacheQuery_cells _ _ _ _)]
  simp [Functor.map_map]

end Line

end

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript Bytes : Type}
  [∀ type, SampleableType (Coin type)] [DecidableEq Bytes] [DecidableEq Claim]
  [DecidableEq Message] {κ σ Answer : Type}

public section

/-- The law of the route of a line: the built player keeps to the budget of the given one,
and the advantage in the non-interactive game is at most its advantage in state restoration. -/
theorem Line.nonInteractive_le (line : Line Claim Message Bytes) (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ) :
    let direct := nonInteractive line drawing hearing (unifSpec + rest) (drawsAnd world) initial
      (beside classes) won noted
    let restored := stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
      (beside classes) won noted
    (∀ budget player, direct.within budget player →
      restored.within budget (line.toStateRestoration player)) ∧
    ∀ budget player, direct.within budget player →
      direct.advantage player ≤ restored.advantage (line.toStateRestoration player) := by
  dsimp only
  refine ⟨fun budget player held => ?_, fun budget player _ => le_of_eq ?_⟩
  · refine within_translated line.handler ∅ _ _ _ _ _ _ _ _ 0 0 _ _ ?_ budget player held
    intro entry member
    rcases List.mem_cons.1 member with rfl | member
    · refine ⟨(cells, Sum.isRight), List.mem_cons_self, rfl, fun asked own => ?_⟩
      exact line.handler_isQueryBoundP _ _ (fun _ => rfl) (fun _ counts => by simp at counts)
        (fun _ _ _ _ => rfl) asked own
    · obtain ⟨named, namedMember, rfl⟩ := List.mem_map.1 member
      refine ⟨(named.1, Sum.elim named.2 fun _ => false),
        List.mem_cons_of_mem _ (List.mem_map_of_mem namedMember), rfl, fun asked own => ?_⟩
      obtain ⟨original, -, rfl⟩ := List.mem_map.1 namedMember
      exact line.handler_isQueryBoundP _ _ (fun _ => rfl) (fun _ counts => counts)
        (fun _ _ _ counts => by simp at counts) asked own
  · refine advantage_translated line.handler ∅ _ _ _ _ _ _ _ _ 0 _ _
      (fun restored => (restored.2.1, line.merge restored.2.2 restored.1)) ?_ ?_ ?_ player
    · change Prod.map id _ <$> (pure (((), ()), (initial, ∅)) : ProbComp _) =
        pure (((), ()), (initial, ∅))
      simp [Line.merge_empty]
    · rintro asked own ⟨state, cells⟩
      exact line.run_handler_merge world noted asked own state cells
    · rintro - ⟨claim, heard, answer⟩ own ⟨state, cells⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind, line.replay_run_merge,
        bind_map_left, map_bind]
      refine bind_congr fun replayed => ?_
      rcases replayed with ⟨_ | ⟨path, transcript⟩, state', cells'⟩
      · simp
      · simp [StateT.mk, StateT.run]

end

@[expose] public section

/-- The route of a line: from the non-interactive game to state restoration, with no
loss. -/
noncomputable def Line.route (line : Line Claim Message Bytes) (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ) :
    Route (nonInteractive line drawing hearing (unifSpec + rest) (drawsAnd world) initial
        (beside classes) won noted)
      [stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
        (beside classes) won noted] :=
  { constructions :=
      (⟨line.toStateRestoration, fun budget => budget,
        (line.nonInteractive_le drawing hearing rest world initial classes won noted).1⟩, ())
    error := fun _ advantages => advantages.headD 0
    monotone := fun _ _ _ related => by
      cases related with
      | nil => exact le_rfl
      | cons first _ => exact first
    bound := (line.nonInteractive_le drawing hearing rest world initial classes won noted).2 }

end

end Demonstrandum
