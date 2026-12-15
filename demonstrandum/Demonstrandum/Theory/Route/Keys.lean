module

public import Demonstrandum.Theory.Route.Carried
public import Demonstrandum.Theory.Line.Route

/-!
# Plays carried at least as well, and a table read through a partial map of keys

Two general parts of carrying a game onto another. A play is carried onto another that wins at
least as often where the setups and the queries agree and, under the carried state, the first
referee says yes at most as often as the second (`play_translated_map_le`,
`advantage_translated_map_le`); this is the carrying of `Demonstrandum.Theory.Route.Carried`
with an inequality of the referees in place of an equation. And a table of seeds is read through
a partial map of keys (`keyHandler`): a key that reads as another key asks the cell of the
other, and a key that reads as none is answered from a table of the handler's own; the merge of
the two tables (`keyMerge`) is the table of the first key space that the handler's run keeps,
with as many cells of the other asked as the run asks.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

/-! ## A play carried onto another that wins at least as often -/

section Carried

variable {Index Index' : Type} {oracles : OracleSpec.{0, 0} Index}
  {oracles' : OracleSpec.{0, 0} Index'} {Own State State' Hidden Input Output Output' : Type}

public section

/-- **A play carried onto another that wins at least as often.** The first game's play by a
player wins at most as often as the second game's play by the translated player whose output is
mapped, where the setups and the queries agree as in `play_translated` and, under the carried
state, the first referee says yes at most as often as the second at the map of what the player
gives. -/
theorem play_translated_map_le
    (handler : QueryImpl oracles (StateT Own (OracleComp oracles'))) (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output' → StateT State' ProbComp Bool) (map : Output → Output')
    (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (referees : ∀ hidden output own state,
      Pr{let won ← (Prod.fst <$> (referee hidden output).run (carry (own, state)))}[won = true] ≤
        Pr{let won ← (Prod.fst <$> (referee' hidden (map output)).run state)}[won = true])
    (player : Input → OracleComp oracles Output) :
    Pr{let won ← play world initial setup referee player}[won = true] ≤
      Pr{let won ← (play world' initial' setup' referee'
        (fun input => map <$> translated handler start player input))}[won = true] := by
  rw [play_map]
  have carried : ∀ (input : Input) (state : State'),
      (simulateQ world (player input)).run (carry (start, state)) =
        Prod.map id carry <$> (simulateQ (underWorld handler world') (player input)).run
          (start, state) := fun input state =>
    (map_run_simulateQ_eq_of_query_map_eq _ _ carry (fun asked restored => by
      rw [← queries asked restored.1 restored.2, underWorld_run, Functor.map_map]
      rfl) (player input) (start, state)).symm
  simp only [play, translated, StateT.run'_eq, StateT.run_bind, ← setups, bind_map_left,
    Prod.map_fst, Prod.map_snd, id_eq, carried, map_bind]
  simp only [← StateT.run'_eq, run_simulateQ_simulateQ_run']
  refine prEvent_bind_mono_of_support _ _ _ fun drawn _ => ?_
  rw [bind_map_left]
  refine prEvent_bind_mono_of_support _ _ _ fun result _ => ?_
  have held := referees drawn.1.1 result.1 result.2.1 result.2.2
  simp only [StateT.run'_eq, Functor.map_map] at held ⊢
  exact held

/-- The advantage of a player in a game carried onto another that wins at least as often is at
most the advantage of the translated player whose output is mapped, under the hypotheses of
`play_translated_map_le` and with one baseline. -/
theorem advantage_translated_map_le
    (handler : QueryImpl oracles (StateT Own (OracleComp oracles'))) (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output' → StateT State' ProbComp Bool) (map : Output → Output')
    (baseline : ENNReal) (classes : List (Key × (Index → Bool)))
    (classes' : List (Key × (Index' → Bool)))
    (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (referees : ∀ hidden output own state,
      Pr{let won ← (Prod.fst <$> (referee hidden output).run (carry (own, state)))}[won = true] ≤
        Pr{let won ← (Prod.fst <$> (referee' hidden (map output)).run state)}[won = true])
    (player : Input → OracleComp oracles Output) :
    (Game.search oracles world initial setup referee baseline classes).advantage player ≤
      (Game.search oracles' world' initial' setup' referee' baseline classes').advantage
        (fun input => map <$> translated handler start player input) :=
  tsub_le_tsub_right (play_translated_map_le handler start world initial setup referee world'
    initial' setup' referee' map carry setups queries referees player) baseline

end

end Carried

/-! ## A table read through a partial map of keys -/

section Keys

variable {K K' Seed : Type} {κ : Type} {rest : OracleSpec.{0, 0} κ}

@[expose] public section

/-- The handler of a partial map of keys: a key that reads as another key asks the cell of the
other, and a key that reads as none is answered from a table of the handler's own. -/
def keyHandler [SampleableType Seed] [DecidableEq K] (read : K → Option K') :
    QueryImpl ((unifSpec + rest) + Table K Seed)
      (StateT (Table K Seed).QueryCache (OracleComp ((unifSpec + rest) + Table K' Seed))) :=
  ⟨fun
    | .inl asked => liftM (((unifSpec + rest) + Table K' Seed).query (.inl asked))
    | .inr key =>
      match read key with
      | some other => liftM (((unifSpec + rest) + Table K' Seed).query (.inr other))
      | none => StateT.mk fun table =>
        liftComp (((Table K Seed).randomOracle key).run table) _⟩

/-- The notes at keys through a partial map of keys: at a key that reads, the note at what it
reads as; none at a key that does not read. -/
def keyNotes {σ : Type} (read : K → Option K') (noted : K' → σ → σ) : K → σ → σ :=
  fun key state =>
    match read key with
    | some other => noted other state
    | none => state

/-- The table of keys that a table of the keys read and a table of the handler's own make
together: at a key that reads, the entry of what it reads as; elsewhere the own table's
entry. -/
def keyMerge (read : K → Option K') (cells : (Table K' Seed).QueryCache)
    (own : (Table K Seed).QueryCache) : (Table K Seed).QueryCache :=
  QueryCache.ofFn fun key =>
    match read key with
    | some other => cells other
    | none => own key

end

public section

variable (read : K → Option K')

theorem keyMerge_apply_of_read (cells : (Table K' Seed).QueryCache)
    (own : (Table K Seed).QueryCache) {key : K} {other : K'} (reads : read key = some other) :
    keyMerge read cells own key = cells other := by
  simp [keyMerge, QueryCache.ofFn, reads]

theorem keyMerge_apply_of_read_none (cells : (Table K' Seed).QueryCache)
    (own : (Table K Seed).QueryCache) {key : K} (reads : read key = none) :
    keyMerge read cells own key = own key := by
  simp [keyMerge, QueryCache.ofFn, reads]

/-- Two empty tables merge to the empty table. -/
theorem keyMerge_empty :
    keyMerge read (∅ : (Table K' Seed).QueryCache) (∅ : (Table K Seed).QueryCache) = ∅ := by
  refine QueryCache.ext fun key => ?_
  cases reads : read key with
  | none => simp [keyMerge_apply_of_read_none read _ _ reads]
  | some other => simp [keyMerge_apply_of_read read _ _ reads]

variable [DecidableEq K]

/-- An entry stored in the own table at a key that does not read is stored in the merged table
there. -/
theorem keyMerge_cacheQuery_own (cells : (Table K' Seed).QueryCache)
    (own : (Table K Seed).QueryCache) {key : K} (reads : read key = none) (seed : Seed) :
    keyMerge read cells (own.cacheQuery key seed) =
      (keyMerge read cells own).cacheQuery key seed := by
  refine QueryCache.ext fun other => ?_
  cases readsOther : read other with
  | none =>
    by_cases same : other = key
    · subst same
      simp [keyMerge_apply_of_read_none read _ _ readsOther]
    · simp [keyMerge_apply_of_read_none read _ _ readsOther, same]
  | some found =>
    have apart : other ≠ key := by
      rintro rfl
      simp [reads] at readsOther
    simp [keyMerge_apply_of_read read _ _ readsOther, apart]

/-- Where the map reads one to one, an entry stored at what a key reads as is stored in the
merged table at the key. -/
theorem keyMerge_cacheQuery_cells [DecidableEq K']
    (apart : ∀ key key' other, read key = some other → read key' = some other → key = key')
    (cells : (Table K' Seed).QueryCache) (own : (Table K Seed).QueryCache) {key : K} {other : K'}
    (reads : read key = some other) (seed : Seed) :
    keyMerge read (cells.cacheQuery other seed) own =
      (keyMerge read cells own).cacheQuery key seed := by
  refine QueryCache.ext fun asked => ?_
  cases readsAsked : read asked with
  | none =>
    have different : asked ≠ key := by
      rintro rfl
      simp [reads] at readsAsked
    simp [keyMerge_apply_of_read_none read _ _ readsAsked, different]
  | some found =>
    by_cases same : found = other
    · subst same
      obtain rfl := apart _ _ _ readsAsked reads
      simp [keyMerge_apply_of_read read _ _ readsAsked]
    · have different : asked ≠ key := by
        rintro rfl
        rw [reads] at readsAsked
        exact same (Option.some.inj readsAsked).symm
      simp [keyMerge_apply_of_read read _ _ readsAsked, different, same]

variable [SampleableType Seed] {σ : Type}

/-- The handler at a key that does not read: a step of its own table. -/
theorem keyHandler_run_of_read_none {key : K} (reads : read key = none)
    (own : (Table K Seed).QueryCache) :
    (keyHandler (rest := rest) read (.inr key)).run own =
      liftComp (((Table K Seed).randomOracle key).run own)
        ((unifSpec + rest) + Table K' Seed) := by
  simp [keyHandler, reads]

/-- A query translated by the handler asks at most one query counted in a class where the query
is counted in the matching class, and none where it is not: the class counts no draw, counts a
query of the other oracles only where the matching class does, and counts the cell of what a key
reads as only where the matching class counts the key. -/
theorem keyHandler_isQueryBoundP
    (counted : (ℕ ⊕ κ) ⊕ K → Bool) (counts : (ℕ ⊕ κ) ⊕ K' → Bool)
    (draws : ∀ bound, counts (.inl (.inl bound)) = false)
    (others : ∀ asked, counts (.inl asked) = true → counted (.inl asked) = true)
    (cellsAt : ∀ key other, read key = some other → counts (.inr other) = true →
      counted (.inr key) = true)
    (asked : (ℕ ⊕ κ) ⊕ K) (own : (Table K Seed).QueryCache) :
    ((keyHandler (rest := rest) read asked).run own).IsQueryBoundP
      (fun index => counts index = true) (if counted asked then 1 else 0) := by
  rcases asked with asked | key
  · simp [keyHandler]
    intro countedHere
    simp [others asked countedHere]
  · cases reads : read key with
    | none =>
      rw [keyHandler_run_of_read_none read reads, liftComp_def]
      refine (isQueryBoundP_simulateQ_zero _ fun drawn => ?_).mono (Nat.zero_le _)
      change IsQueryBoundP (liftM (((unifSpec + rest) + Table K' Seed).query
        (.inl (.inl drawn)))) _ 0
      simp [draws]
    | some other =>
      simp [keyHandler, reads]
      intro countedHere
      simp [cellsAt key other reads countedHere]

/-- A query translated by the handler and run in the world of the table of what keys read as
is the query in the world of the table of keys at the merged table, the other oracles' state
taking note of a key at what it reads as. -/
theorem run_keyHandler_keyMerge [DecidableEq K']
    (apart : ∀ key key' other, read key = some other → read key' = some other → key = key')
    (world : QueryImpl rest (StateT σ ProbComp)) (noted : K' → σ → σ)
    (asked : (ℕ ⊕ κ) ⊕ K) (own : (Table K Seed).QueryCache) (state : σ)
    (cells : (Table K' Seed).QueryCache) :
    (fun result => (result.1.1, (result.2.1, keyMerge read result.2.2 result.1.2))) <$>
        (simulateQ (tableWorld (drawsAnd world) noted)
          ((keyHandler read asked).run own)).run (state, cells) =
      (tableWorld (drawsAnd world) (keyNotes read noted) asked).run
        (state, keyMerge read cells own) := by
  rcases asked with asked | key
  · simp [keyHandler]
    rw [tableWorld_run_inl, tableWorld_run_inl]
    simp [Functor.map_map]
  · cases reads : read key with
    | none =>
      simp only [keyHandler_run_of_read_none read reads, simulateQ_tableWorld_liftComp,
        tableWorld_run_inr, keyNotes, reads]
      rw [← randomOracle_run_map (keyMerge read cells) key key
        (fun own => keyMerge_apply_of_read_none read _ _ reads)
        (fun own seed => keyMerge_cacheQuery_own read _ _ reads seed)]
      simp [Functor.map_map]
    | some other =>
      simp [keyHandler, reads]
      rw [tableWorld_run_inr, tableWorld_run_inr, ← randomOracle_run_map
        (fun cells => keyMerge read cells own) other key
        (fun cells => keyMerge_apply_of_read read _ _ reads)
        (fun cells seed => keyMerge_cacheQuery_cells read apart _ _ reads seed)]
      simp only [Functor.map_map, keyNotes, reads]
      rfl

end

end Keys

end Demonstrandum
