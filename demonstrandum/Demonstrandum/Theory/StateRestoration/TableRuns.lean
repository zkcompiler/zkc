module

public import Demonstrandum.Theory.StateRestoration.Replay
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedFreshQueryInfinite

/-!
# Runs over a table of seeds

The games of state restoration draw a cell of the table when it is first asked. Beside a
player's own draws, that world is the probability library's random oracle, whose state is the
cache of the cells asked, so the game is a run of one computation, the player and then the
referee's replay, against the random oracle (`stateRestoration_ownDraws_advantage`). The
library bounds an event of such a run, on any set of keys, by a cost of each key asked, where
every run against a table given at once that has the event asks a key that is bad for that
table, and a key is bad with at most its cost when its own cell is drawn again.

This module gives the parts of that argument which do not read the interaction's record: the
run against a table given at once of a replay is the replay from that table, and it asks the
cell of every block that the replay reaches; a player within a number of cells costs at most
that number of the largest cost; and a replay costs at most the errors that the hearing process
sums along each branch, each block at the error of the values heard before it.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript Seed : Type}

@[expose] public section

/-- The cell of a claim at the values heard before a block, asked as a query of the table. -/
def cellQuery (claim : Claim) (before : List Message) :
    OracleComp (unifSpec + Cells Claim Message Seed) Seed :=
  liftM ((unifSpec + Cells Claim Message Seed).query (.inr (claim, before)))

/-- The play of state restoration beside a player's own draws as one computation over the
oracles: the player, then the replay of what it gave with the cells it asks, then the verdict
`wins`. -/
noncomputable def restorationExperiment [∀ type, SampleableType (Coin type)] {Answer : Type}
    (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    (wins : Claim → Path Message CoinType Coin → Transcript → Answer → Bool)
    (player : Unit → OracleComp (unifSpec + Cells Claim Message drawing.Seed)
      (Claim × List Message × Answer)) :
    OracleComp (unifSpec + Cells Claim Message drawing.Seed) Bool := do
  let given ← player ()
  let replayed ← replay drawing.draw (cellQuery given.1) (hearing given.1) [] given.2.1
  pure (match replayed with
    | none => false
    | some (path, transcript) => wins given.1 path transcript given.2.2)

open Classical in
/-- The verdict of the game of an interaction whose decision reads no world: the decision
accepts the replayed transcript with the output, the witness of the output is in its relation,
and the extractor gives no witness of the claim along the path. -/
noncomputable def Interaction.wins {Output Witness OutputWitness : Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path Message CoinType Coin → Output → OutputWitness → Option Witness)
    (claim : Claim) (path : Path Message CoinType Coin) (transcript : Transcript)
    (answer : Output × OutputWitness) : Bool :=
  decide (interaction.accepts claim transcript answer.1 ∧ relationOut answer.1 answer.2 ∧
    ¬ ∃ witness, extract claim path answer.1 answer.2 = some witness ∧ relationIn claim witness)

/-- A cache of a table agrees with a table given at once where it holds a value. -/
def CacheAgrees {D : Type} {R : D → Type} (table : ∀ key, R key)
    (cache : (ofFn R).QueryCache) : Prop :=
  ∀ key value, cache key = some value → value = table key

end

public section

/-! ## The game as a run against the random oracle -/

/-- Beside a player's own draws, the world of a table is the random oracle on the cache of its
cells. -/
theorem tableWorld_ownDraws_run [DecidableEq Claim] [DecidableEq Message] [SampleableType Seed]
    (noted : Claim × List Message → Unit → Unit)
    (asked : (unifSpec + Cells Claim Message Seed).Domain)
    (state : Unit × (Cells Claim Message Seed).QueryCache) :
    Prod.map id Prod.snd <$> ((tableWorld ownDraws noted) asked).run state =
      ((Cells Claim Message Seed).romImpl asked).run state.2 := by
  rcases state with ⟨_, table⟩
  rcases asked with n | key
  · simp [tableWorld, ownDraws, unifFwdImpl]
  · simp [tableWorld]

/-- The advantage in a game of state restoration beside a player's own draws, whose verdict
reads nothing but what the referee replayed, is the chance that the experiment of the player
gives true against the random oracle. -/
theorem stateRestoration_ownDraws_advantage [∀ type, SampleableType (Coin type)]
    [DecidableEq Claim] [DecidableEq Message] {Answer : Type}
    (drawing : Drawing CoinType Coin) (hearing : Claim → Hearing Message CoinType Coin Transcript)
    (wins : Claim → Path Message CoinType Coin → Transcript → Answer → Bool)
    (player : Unit → OracleComp (unifSpec + Cells Claim Message drawing.Seed)
      (Claim × List Message × Answer)) :
    (Demonstrandum.stateRestoration drawing hearing unifSpec ownDraws () []
      (fun _ claim path transcript answer => pure (wins claim path transcript answer))).advantage
        player =
    Pr{let run ← randomOracleLoggedRun (restorationExperiment drawing hearing wins player)}[
      run.1.1 = true] := by
  show Pr{let won ← play _ _ _ _ player}[won = true] - 0 = _
  rw [tsub_zero, ← prEvent_map (randomOracleLoggedRun _) (fun run => run.1.1) (fun b => b = true)]
  congr 2
  have projected := map_run_simulateQ_eq_of_query_map_eq _ _ Prod.snd
    (tableWorld_ownDraws_run (fun _ state => state))
    (restorationExperiment drawing hearing wins player) ((), ∅)
  rw [← randomOracleLoggedRun_project] at projected
  have first : (fun run => run.1.1) <$>
      randomOracleLoggedRun (restorationExperiment drawing hearing wins player) =
      Prod.fst <$> (simulateQ (tableWorld ownDraws fun _ state => state)
        (restorationExperiment drawing hearing wins player)).run ((), ∅) := by
    have mapped := congrArg (Prod.fst <$> ·) projected
    simp only [Functor.map_map] at mapped
    exact mapped.symm
  rw [first]
  unfold play restorationExperiment
  simp [StateT.run'_eq, simulateQ_bind, simulateQ_replay, cellQuery]
  refine bind_congr fun given => ?_
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun replayed => ?_
  rcases replayed with ⟨_ | ⟨path, transcript⟩, state⟩ <;> simp

/-- The advantage in the game of an interaction whose decision reads no world is the chance that
the experiment of the player, with that game's verdict, gives true against the random
oracle. -/
theorem Interaction.stateRestoration_advantage [∀ type, SampleableType (Coin type)]
    [DecidableEq Claim] [DecidableEq Message] {Output Witness OutputWitness : Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (drawing : Drawing CoinType Coin)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path Message CoinType Coin → Output → OutputWitness → Option Witness)
    (player : (interaction.stateRestoration drawing relationIn relationOut extract).Player) :
    (interaction.stateRestoration drawing relationIn relationOut extract).advantage player =
      Pr{let run ← randomOracleLoggedRun (restorationExperiment drawing interaction.hearing
        (interaction.wins relationIn relationOut extract) player)}[run.1.1 = true] :=
  stateRestoration_ownDraws_advantage drawing interaction.hearing
    (interaction.wins relationIn relationOut extract) player

/-! ## Runs against a table given at once -/

/-- The distinct keys of two logs in sequence. -/
theorem freshKeysOfLog_append {D : Type} {R : D → Type} [DecidableEq D]
    (first second : QueryLog (ofFn R)) :
    freshKeysOfLog (first ++ second) = freshKeysOfLog first ∪ freshKeysOfLog second := by
  simp [freshKeysOfLog, List.map_append, List.toFinset_append]

/-- A run of nothing against a table given at once gives its value, asks nothing and keeps the
cache. -/
theorem fixedTableLoggedRun_pure {D α : Type} {R : D → Type} [DecidableEq D] (value : α)
    (table : ∀ key, R key) (cache : (ofFn R).QueryCache) :
    fixedTableLoggedRun (pure value : OracleComp (unifSpec + ofFn R) α) table cache =
      pure ((value, []), cache) := by
  simp [fixedTableLoggedRun]

/-- One cell asked against a table given at once, from a cache that agrees with it: the
table's seed, and a cache that agrees with it. -/
theorem fixedTable_step {D : Type} {R : D → Type} [DecidableEq D] (table : ∀ key, R key)
    {cache : (ofFn R).QueryCache} (agrees : CacheAgrees table cache) (key : D) {answer : R key}
    {after : (ofFn R).QueryCache}
    (step : (answer, after) ∈
      support ((((QueryImpl.ofFn table).liftTarget ProbComp).withCaching key).run cache)) :
    answer = table key ∧ CacheAgrees table after := by
  cases cached : cache key with
  | none =>
    rw [QueryImpl.withCaching_run_none _ cached] at step
    have lifted : (QueryImpl.liftTarget ProbComp (QueryImpl.ofFn table)) key =
        (pure (table key) : ProbComp (R key)) := by
      change (liftM (pure (table key) : Id (R key)) : ProbComp (R key)) = _
      exact liftM_pure _
    rw [lifted, map_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨rfl, fun other value found => ?_⟩
    by_cases same : other = key
    · subst same
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at found
      exact found.symm
    · rw [QueryCache.cacheQuery_of_ne _ _ same] at found
      exact agrees _ _ found
  | some value =>
    rw [QueryImpl.withCaching_run_some _ cached] at step
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    exact ⟨agrees _ _ cached, agrees⟩

/-- A run against a table given at once keeps a cache that agrees with it. -/
theorem CacheAgrees.of_mem_support_fixedTableLoggedRun {D α : Type} {R : D → Type}
    [DecidableEq D] (program : OracleComp (unifSpec + ofFn R) α) (table : ∀ key, R key)
    {cache : (ofFn R).QueryCache} (agrees : CacheAgrees table cache)
    {run : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (found : run ∈ support (fixedTableLoggedRun program table cache)) :
    CacheAgrees table run.2 := by
  induction program using OracleComp.inductionOn generalizing cache run with
  | pure value =>
    rw [fixedTableLoggedRun_pure, support_pure, Set.mem_singleton_iff] at found
    subst found
    exact agrees
  | query_bind asked next holds =>
    rw [fixedTableLoggedRun_bind] at found
    rcases asked with n | key
    · rw [fixedTableLoggedRun_uniformQuery, bind_map_left] at found
      obtain ⟨answer, _, rest⟩ := (mem_support_bind_iff _ _ _).mp found
      exact holds answer agrees (by simpa using rest)
    · rw [fixedTableLoggedRun_hashQuery, bind_map_left] at found
      obtain ⟨⟨answer, after⟩, step, rest⟩ := (mem_support_bind_iff _ _ _).mp found
      obtain ⟨_, agreesAfter⟩ := fixedTable_step table agrees key step
      rw [support_map] at rest
      obtain ⟨inner, innerFound, rfl⟩ := rest
      exact holds answer agreesAfter (run := inner) innerFound

/-- A run against a table given at once of a computation and a pure function of its value. -/
theorem mem_support_fixedTableLoggedRun_bind_pure {D α β : Type} {R : D → Type}
    [DecidableEq D] (program : OracleComp (unifSpec + ofFn R) α) (change : α → β)
    (table : ∀ key, R key) (cache : (ofFn R).QueryCache)
    {run : (β × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (found : run ∈ support (fixedTableLoggedRun (program >>= fun value => pure (change value))
      table cache)) :
    ∃ inner ∈ support (fixedTableLoggedRun program table cache),
      run = ((change inner.1.1, inner.1.2), inner.2) := by
  rw [fixedTableLoggedRun_bind] at found
  obtain ⟨inner, innerFound, rest⟩ := (mem_support_bind_iff _ _ _).mp found
  rw [fixedTableLoggedRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at rest
  exact ⟨inner, innerFound, by rw [rest, List.append_nil]⟩

/-- A block settled against a table given at once, from a cache that agrees with it: the
settling from the table's seeds, with the cell of the block asked where the process stands at
a block. -/
theorem mem_support_fixedTableLoggedRun_settle_bind [DecidableEq Claim] [DecidableEq Message]
    {β : Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (table : Claim × List Message → Seed) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before : List Message)
    (next : Option (Path Message CoinType Coin × Hearing Message CoinType Coin Transcript) →
      OracleComp (unifSpec + Cells Claim Message Seed) β)
    {cache : (Cells Claim Message Seed).QueryCache} (agrees : CacheAgrees table cache)
    {run : (β × QueryLog (Cells Claim Message Seed)) × (Cells Claim Message Seed).QueryCache}
    (found : run ∈ support (fixedTableLoggedRun
      (settle draw (cellQuery claim) hearing before >>= next) table cache)) :
    ∃ after, CacheAgrees table after ∧ ∃ inner ∈ support (fixedTableLoggedRun
        (next (settle (m := Id) draw (fun heard => table (claim, heard)) hearing before).run)
        table after),
      run = ((inner.1.1, (if hearing.atCoin then [⟨(claim, before), table (claim, before)⟩]
        else []) ++ inner.1.2), inner.2) := by
  cases hearing with
  | coin type following =>
    simp only [settle, cellQuery, bind_map_left] at found
    rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_hashQuery, bind_map_left] at found
    obtain ⟨⟨answer, after⟩, step, rest⟩ := (mem_support_bind_iff _ _ _).mp found
    obtain ⟨rfl, agreesAfter⟩ := fixedTable_step table agrees (claim, before) step
    rw [support_map] at rest
    obtain ⟨inner, innerFound, rfl⟩ := rest
    exact ⟨after, agreesAfter, inner, innerFound, rfl⟩
  | done transcript =>
    simp only [settle, pure_bind] at found
    exact ⟨cache, agrees, run, found, rfl⟩
  | reject =>
    simp only [settle, pure_bind] at found
    exact ⟨cache, agrees, run, found, rfl⟩
  | hear following =>
    simp only [settle, pure_bind] at found
    exact ⟨cache, agrees, run, found, rfl⟩

/-- The run of a replay against a table given at once, from a cache that agrees with it: the
replay from the table's seeds, and the cell of every block that the replay reaches is asked. -/
theorem mem_support_fixedTableLoggedRun_replay [DecidableEq Claim] [DecidableEq Message]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (table : Claim × List Message → Seed) (claim : Claim) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before rest : List Message) →
    {cache : (Cells Claim Message Seed).QueryCache} → CacheAgrees table cache →
    {run : (Option (Path Message CoinType Coin × Transcript) ×
      QueryLog (Cells Claim Message Seed)) × (Cells Claim Message Seed).QueryCache} →
    run ∈ support (fixedTableLoggedRun (replay draw (cellQuery claim) hearing before rest)
      table cache) →
    run.1.1 = (replay (m := Id) draw (fun heard => table (claim, heard)) hearing before rest).run ∧
    ∀ count path reached,
      Hearing.reach draw (fun heard => table (claim, heard)) hearing before (rest.take count) =
        some (path, reached) →
      reached.atCoin = true → (claim, before ++ rest.take count) ∈ freshKeysOfLog run.1.2
  | hearing, before, [], cache, agrees, run, found => by
    rw [replay.eq_1] at found
    obtain ⟨after, _, inner, innerFound, rfl⟩ :=
      mem_support_fixedTableLoggedRun_settle_bind draw table claim hearing before _ agrees found
    refine ⟨?_, fun count path reached reachedAt coin => ?_⟩
    · rw [replay.eq_1, Id.run_bind]
      revert innerFound
      generalize (settle (m := Id) draw (fun heard => table (claim, heard)) hearing before).run =
        settled
      intro innerFound
      rcases settled with _ | ⟨coins, _ | _ | _ | _⟩ <;>
        simp only [fixedTableLoggedRun_pure, support_pure, Set.mem_singleton_iff] at innerFound <;>
        rw [innerFound] <;> rfl
    · simp only [List.take_nil, Hearing.reach, Option.some.injEq, Prod.mk.injEq] at reachedAt
      obtain ⟨_, rfl⟩ := reachedAt
      simp [coin]
  | hearing, before, message :: rest, cache, agrees, run, found => by
    rw [replay.eq_2] at found
    obtain ⟨after, agreesAfter, inner, innerFound, rfl⟩ :=
      mem_support_fixedTableLoggedRun_settle_bind draw table claim hearing before _ agrees found
    have asked : hearing.atCoin = true → (claim, before ++ List.take 0 (message :: rest)) ∈
        freshKeysOfLog ((if hearing.atCoin then [⟨(claim, before), table (claim, before)⟩]
          else []) ++ inner.1.2) := by
      intro coin
      simp [coin]
    have later : ∀ key, key ∈ freshKeysOfLog inner.1.2 → key ∈ freshKeysOfLog
        ((if hearing.atCoin then [⟨(claim, before), table (claim, before)⟩] else []) ++
          inner.1.2) := by
      intro key member
      rw [freshKeysOfLog_append]
      exact Finset.mem_union_right _ member
    have first : ∀ path reached, Hearing.reach draw (fun heard => table (claim, heard)) hearing
        before (List.take 0 (message :: rest)) = some (path, reached) → reached = hearing := by
      intro path reached reachedAt
      simp only [List.take_zero, Hearing.reach, Option.some.injEq, Prod.mk.injEq] at reachedAt
      exact reachedAt.2.symm
    cases settled : (settle (m := Id) draw (fun heard => table (claim, heard)) hearing before).run
      with
    | none =>
      rw [settled] at innerFound
      simp only [fixedTableLoggedRun_pure, support_pure, Set.mem_singleton_iff] at innerFound
      subst innerFound
      refine ⟨by rw [replay.eq_2, Id.run_bind, settled]; rfl,
        fun count path reached reachedAt coin => ?_⟩
      cases count with
      | zero => exact asked (first path reached reachedAt ▸ coin)
      | succ count => simp [Hearing.reach, settled] at reachedAt
    | some value =>
      obtain ⟨coins, after'⟩ := value
      cases after' with
      | hear next =>
        rw [settled] at innerFound
        obtain ⟨tailRun, tailFound, rfl⟩ :=
          mem_support_fixedTableLoggedRun_bind_pure _ _ table after innerFound
        obtain ⟨tailEq, tailKeys⟩ := mem_support_fixedTableLoggedRun_replay draw table claim
          (next message) (before ++ [message]) rest agreesAfter tailFound
        refine ⟨?_, fun count path reached reachedAt coin => ?_⟩
        · rw [replay.eq_2, Id.run_bind, settled]
          simp only [Id.run_bind, Id.run_pure, tailEq]
        · cases count with
          | zero => exact asked (first path reached reachedAt ▸ coin)
          | succ count =>
            simp only [List.take_succ_cons, Hearing.reach, settled] at reachedAt
            obtain ⟨⟨tailPath, tailReached⟩, tailReach, same⟩ := Option.map_eq_some_iff.mp reachedAt
            simp only [Prod.mk.injEq] at same
            rw [← same.2] at coin
            have member := later _ (tailKeys count tailPath tailReached tailReach coin)
            simpa [List.append_assoc] using member
      | done transcript | reject | coin type following =>
        rw [settled] at innerFound
        simp only [fixedTableLoggedRun_pure, support_pure, Set.mem_singleton_iff] at innerFound
        subst innerFound
        refine ⟨by rw [replay.eq_2, Id.run_bind, settled]; rfl,
          fun count path reached reachedAt coin => ?_⟩
        cases count with
        | zero => exact asked (first path reached reachedAt ▸ coin)
        | succ count => simp [Hearing.reach, settled] at reachedAt

/-! ## Costs -/

/-- A player within a number of cells costs at most that number of the largest cost of a cell,
where a player's own draw costs nothing. -/
theorem worstCaseCostBound_of_isQueryBoundP {D α : Type} {R : D → Type}
    (program : OracleComp (unifSpec + ofFn R) α) (count : Nat)
    (bounded : program.IsQueryBoundP (fun index => index.isRight = true) count)
    (cost : D → ENNReal) (largest : ENNReal) (atMost : ∀ key, cost key ≤ largest) :
    WorstCaseCostBound program ⟨Sum.elim (fun _ => 0) cost⟩ (count * largest) := by
  induction program using OracleComp.inductionOn generalizing count with
  | pure value => simp
  | query_bind asked next holds =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    rcases asked with n | key
    · have first : WorstCaseCostBound
          (liftM ((unifSpec + ofFn R).query (Sum.inl n)) : OracleComp (unifSpec + ofFn R) _)
          ⟨Sum.elim (fun _ => 0) cost⟩ 0 :=
        worstCaseCostBound_query (Sum.inl n) _
      exact (WorstCaseCostBound.bind first fun answer =>
        holds answer count (by simpa using bounded.2 answer)).mono (by simp)
    · have positive : 0 < count := by simpa using bounded.1
      have first : WorstCaseCostBound
          (liftM ((unifSpec + ofFn R).query (Sum.inr key)) : OracleComp (unifSpec + ofFn R) _)
          ⟨Sum.elim (fun _ => 0) cost⟩ largest :=
        (worstCaseCostBound_query (Sum.inr key) _).mono (atMost key)
      refine (WorstCaseCostBound.bind first fun answer =>
        holds answer (count - 1) (by simpa using bounded.2 answer)).mono (le_of_eq ?_)
      obtain ⟨fewer, rfl⟩ := Nat.exists_eq_add_of_lt positive
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]

/-- A replay costs at most the errors that the hearing process sums along each branch, where a
block costs the ratio times the error of the values heard before it. -/
theorem worstCaseCostBound_replay (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (claim : Claim) (keyed : Claim → List Message → ENNReal) (ratio : ENNReal) :
    (rest : List Message) → (hearing : Hearing Message CoinType Coin Transcript) →
    (before : List Message) → (bound : ENNReal) →
    hearing.errorsAtMost (keyed claim) before bound →
    WorstCaseCostBound (replay draw (cellQuery claim) hearing before rest)
      ⟨Sum.elim (fun _ => 0) fun key => ratio * keyed key.1 key.2⟩ (ratio * bound)
  | [], .done _, _, _, _ => by rw [replay.eq_1]; simp [settle]
  | [], .reject, _, _, _ => by rw [replay.eq_1]; simp [settle]
  | [], .hear _, _, _, _ => by rw [replay.eq_1]; simp [settle]
  | [], .coin type following, before, bound, errors => by
    obtain ⟨inner, sum, _⟩ := errors
    rw [replay.eq_1]
    simp only [settle, cellQuery, bind_map_left]
    refine (WorstCaseCostBound.bind (B := 0) ((worstCaseCostBound_query _ _).mono le_rfl)
      fun seed => ?each).mono ?total
    case total =>
      exact (le_of_eq (add_zero _)).trans (mul_le_mul_right (le_trans le_self_add sum) ratio)
    case each =>
      split <;> simp
  | _ :: _, .done _, _, _, _ => by rw [replay.eq_2]; simp [settle]
  | _ :: _, .reject, _, _, _ => by rw [replay.eq_2]; simp [settle]
  | message :: rest, .hear following, before, bound, errors => by
    rw [replay.eq_2]
    simp only [settle, pure_bind]
    refine (WorstCaseCostBound.bind (B := 0)
      (worstCaseCostBound_replay draw claim keyed ratio rest (following message)
        (before ++ [message]) bound (errors message)) fun _ => by simp).mono (by simp)
  | message :: rest, .coin type following, before, bound, errors => by
    obtain ⟨inner, sum, inside⟩ := errors
    rw [replay.eq_2]
    simp only [settle, cellQuery, bind_map_left]
    refine (WorstCaseCostBound.bind (B := ratio * inner)
      ((worstCaseCostBound_query _ _).mono le_rfl) fun seed => ?each).mono ?total
    case total => exact (le_of_eq (mul_add ratio _ _).symm).trans (mul_le_mul_right sum ratio)
    case each =>
      cases drawn : Hearing.blockFrom draw 0 (.coin type following) seed with
      | none => simp
      | some value =>
        obtain ⟨coins, after⟩ := value
        have afterInside := Hearing.errorsInside_blockFrom draw (keyed claim) before inner
          (hearing := .coin type following) inside drawn
        cases after with
        | hear next =>
          exact (WorstCaseCostBound.bind (B := 0)
            (worstCaseCostBound_replay draw claim keyed ratio rest (next message)
              (before ++ [message]) inner (afterInside message)) fun _ => by simp).mono
            (by simp)
        | done _ | reject | coin _ _ => simp

end

end Demonstrandum
