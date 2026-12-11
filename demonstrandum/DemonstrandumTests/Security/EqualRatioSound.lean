module

public import Demonstrandum.Security.GoalStatement
public import Demonstrandum.Security.Carried
import Demonstrandum.Security.Line
import Demonstrandum.Security.Worlds
public import Demonstrandum.Security.StateRestoration
public import DemonstrandumTests.Security.EqualRatio
public import DemonstrandumTests.Security.EqualRatioScheme

/-!
The statement of a goal of a scheme in code, closed: the scheme whose claim is that one value
is the same multiple of two bases, in a model whose `challenge` is a random oracle, is sound
with the error that its goal states (`sound`). The statement and its proof rest on no hole.

The chain: the theory's game of soundness at the scheme runs the verifier's code under the
model's world (`plays`); that game is carried onto state restoration of the protocol, where a
challenge is the cell at its claim after its commitment and a sample is a draw of the
player's own (`advantage_eq`, `within_restored`); the round-by-round record of the protocol
bounds state restoration; and the bound is the value of the error that the goal states.

What this is and is not. The joint is evidence for this verifier: the equation of its
referee is proved from the meaning of its code, and the equations of the world follow the
layout of a model's world as it is written. A statement of it for every verifier of a
description waits on the deployment of a scheme. The challenge is asked at typed values, so
no transcript line and no format is in the chain.
-/

namespace DemonstrandumTests.Security.EqualRatioSound

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Security.EqualRatioScheme

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

local notation "I" => interpretation F

/-! ## The model -/

/-- What the challenge is asked at: a claim and a commitment. -/
abbrev Asked := (F × F × F × F) × (F × F)

/-- The values of a node of the challenge, as what it is asked at. -/
def askedAt (values : (F × F × F × F × Unit) × (F × F × Unit) × Unit) : Asked F :=
  ((values.1.1, values.1.2.1, values.1.2.2.1, values.1.2.2.2.1), (values.2.1.1, values.2.1.2.1))

/-- The typed signature of the challenge, and the lens: a node is one typed query. -/
def challengeLens : Lens I [challenge.key] where
  Index := Asked F
  typed := Asked F →ₒ F
  ask := ⟨fun operation => by
    obtain ⟨⟨declaration, naturals, types, admitted, value⟩, inside⟩ := operation
    have same := declaration_of_key challenge declaration naturals types admitted rfl inside
    subst same
    exact liftM ((Asked F →ₒ F).query
      (askedAt F (show (F × F × F × F × Unit) × (F × F × Unit) × Unit from value)))⟩

/-- The name of the ideal implementation of the challenge, and of its class of queries. -/
def oracle : Key := key% "oracle"

/-- The model: the field's elements are drawn uniformly, and the challenge is a random
oracle. -/
noncomputable def model : Model vocabulary where
  interpretation := I
  sampling := ⟨fun key _ => by
    show SampleableType (carrier F key)
    unfold carrier
    split <;> infer_instance⟩
  ideals := [⟨oracle, [challenge.key], (challengeLens F).world ∅ (Asked F →ₒ F).randomOracle⟩]
  problem := fun _ => none

/-! ## The game of soundness at the scheme -/

open Classical in
/-- The game of soundness of the scheme in the model, written out. -/
noncomputable def game (size : Nat) : Game :=
  (model F).search fun (given : ElAll (I).carrier [.bytes, claimG, proofG]) => do
    let outcome ← (model F).runs (scheme size).verify (scheme size).naturals
      (encodeAll (I).carrier [.bytes, claimG, proofG] given)
    pure (notRejected outcome && decide (¬ ∃ witnessed,
      relates I (goal size).relation (scheme size).naturals
        [encode (I).carrier claimG given.2.1, encode (I).carrier fieldG witnessed]))

omit [Fintype F] in
/-- The theory's game of soundness at the scheme and its goal is that game. -/
theorem plays (size : Nat) :
    soundness (model F) (scheme size) (goal size) = some (game F size) := by
  have verifies : parametersAt (scheme size).verify (scheme size).naturals =
      [.bytes, claimG, proofG] := rfl
  have relates : parametersAt (goal size).relation (scheme size).naturals = [claimG, fieldG] := rfl
  simp only [soundness, verifies, relates]
  split
  · rfl
  · next wrong => exact absurd ⟨trivial, rfl⟩ wrong

/-! ## The game carried onto state restoration -/

/-- What a player of the game gives, as what a player of state restoration gives: the claim,
the commitment and the response as heard values, and no output. -/
def heard (values : ByteArray × (F × F × F × F × Unit) × ((F × F × Unit) × F × Unit) × Unit) :
    EqualRatio.Claim F × List (EqualRatio.Said F) × (Unit × Unit) :=
  (⟨values.2.1.1, values.2.1.2.1, values.2.1.2.2.1, values.2.1.2.2.2.1⟩,
    [.commitment values.2.2.1.1.1 values.2.2.1.1.2.1, .response values.2.2.1.2.1], ((), ()))

-- What a player of the game gives is of that type.
example : ElAll (I).carrier [.bytes, claimG, proofG] =
    (ByteArray × (F × F × F × F × Unit) × ((F × F × Unit) × F × Unit) × Unit) := rfl

open EqualRatio in
/-- The cell of state restoration that a challenge is: at the claim, after the commitment. -/
def cellOf (asked : Asked F) : Claim F × List (Said F) :=
  (⟨asked.1.1, asked.1.2.1, asked.1.2.2.1, asked.1.2.2.2⟩, [.commitment asked.2.1 asked.2.2])

/-- The oracles of state restoration of the protocol: a player's own draws and the cells. -/
abbrev Restoring := unifSpec + Cells (EqualRatio.Claim F) (EqualRatio.Said F) F

/-- What a player of the game asks, as what a player of state restoration asks: a challenge
is the cell at its claim after its commitment, and a sample is a draw of the player's own. -/
noncomputable def carried : QueryImpl (restrict I (within (model F).asked))
    (StateT Unit (OracleComp (Restoring F))) :=
  ⟨fun operation =>
    if isChallenge : within [challenge.key] operation.val = true then
      liftM (simulateQ (⟨fun asked => liftM ((Restoring F).query (.inr (cellOf F asked)))⟩ :
          QueryImpl (Asked F →ₒ F) (OracleComp (Restoring F)))
        ((challengeLens F).ask ⟨operation.val, isChallenge⟩))
    else
      liftM (liftComp (((model F).sampling.samples.handler ⟨operation.val, by
        have either := operation.property
        simp only [within, Model.asked, model, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.or_eq_true] at either isChallenge ⊢
        exact either.resolve_right isChallenge⟩).run' ()) (Restoring F))⟩

/-- The state of the model's world that a state of state restoration is: the random oracle
of the challenge holds what the cells after a commitment hold, and nothing else was touched. -/
noncomputable def carry (state : Unit × (Unit × (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache)) :
    (model F).world.State :=
  show List (Val (I).carrier) × (Unit × (Unit × (List (Sent I) × ((Asked F →ₒ F).QueryCache × Unit))))
    from ([], ((), ((), ([], (⟨fun asked => state.2.2 (cellOf F asked)⟩, ())))))

/-- The game of state restoration of the protocol, of what a player of the scheme's game
gives. -/
noncomputable def restored : Game :=
  (EqualRatio.interaction F).stateRestoration (EqualRatio.oneCoin F) (EqualRatio.related F)
    (fun _ (_ : Unit) => True) (EqualRatio.keeps F).extract

/-! ## The model's world, side by side -/

/-- The model's draws, at the interpretation. -/
noncomputable abbrev drawing : Sampling I := (model F).sampling

/-- The model's world at the interpretation, as the worlds side by side that it is: the wire,
the coins, the samples, the store and the random oracle of the challenge. -/
noncomputable abbrev whole : World I ([Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++
    (storeKeys vocabulary ++ ([challenge.key] ++ []))))) :=
  (World.wire I).or ((drawing F).coins.or ((drawing F).samples.or ((World.store I).or
    (((challengeLens F).world ∅ (Asked F →ₒ F).randomOracle).or (World.none I)))))

omit [Fintype F] in
/-- The model's world answers an operation as those worlds side by side answer it. -/
theorem model_world_run (operation : { operation : Operation I //
      within (model F).provides operation = true }) (state : (model F).world.State) :
    ((model F).world.handler operation).run state =
      ((whole F).handler ⟨operation.val, operation.property⟩).run state := rfl

/-- The state of the model's world, by its parts. -/
abbrev stateOf (said : List (Val (I).carrier)) (sent : List (Sent I))
    (cache : (Asked F →ₒ F).QueryCache) : (whole F).State :=
  (said, ((), ((), (sent, (cache, ())))))

omit [Fintype F] in
/-- The ideal implementation of the challenge answers a node by the random oracle at what the
node is asked at. -/
theorem oracle_handler (g h u v a b : F)
    (inside : within [challenge.key] (asks F g h u v a b) = true)
    (cache : (Asked F →ₒ F).QueryCache) :
    (((challengeLens F).world ∅ (Asked F →ₒ F).randomOracle).handler
        ⟨asks F g h u v a b, inside⟩).run cache =
      ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run cache := by
  show (simulateQ (Asked F →ₒ F).randomOracle
    (liftM ((Asked F →ₒ F).query ((g, h, u, v), (a, b))))).run cache = _
  rw [simulateQ_spec_query]

omit [Fintype F] in
/-- The model's world answers a node of the challenge by the random oracle, and leaves every
other part of its state as it was. -/
theorem world_challenge (g h u v a b : F)
    (inside : within ([Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++
      (storeKeys vocabulary ++ ([challenge.key] ++ []))))) (asks F g h u v a b) = true)
    (said : List (Val (I).carrier)) (sent : List (Sent I))
    (cache : (Asked F →ₒ F).QueryCache) :
    ((whole F).handler ⟨asks F g h u v a b, inside⟩).run (stateOf F said sent cache) =
      (fun result => (result.1, stateOf F said sent result.2)) <$>
        ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run cache := by
  rw [World.or_handler_run_of_right, World.or_handler_run_of_right,
    World.or_handler_run_of_right, World.or_handler_run_of_right,
    World.or_handler_run_of_left, oracle_handler]
  · erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  all_goals rfl

omit [Fintype F] in
/-- The model's world answers a sample by the model's sampling, and leaves its state as it
was. -/
theorem world_sample (operation : Operation I)
    (inside : within ([Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++
      (storeKeys vocabulary ++ ([challenge.key] ++ []))))) operation = true)
    (inSample : within [Core.sample.key] operation = true)
    (said : List (Val (I).carrier)) (sent : List (Sent I))
    (cache : (Asked F →ₒ F).QueryCache) :
    ((whole F).handler ⟨operation, inside⟩).run (stateOf F said sent cache) =
      (fun value => (value, stateOf F said sent cache)) <$>
        ((drawing F).samples.handler ⟨operation, inSample⟩).run' () := by
  have key : operation.declaration.key = Core.sample.key := by simpa [within] using inSample
  rw [World.or_handler_run_of_right, World.or_handler_run_of_right,
    World.or_handler_run_of_left]
  · erw [StateT.run_of_unit, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  all_goals simp +decide [within, key]

/-! ## The cells as the cache of the random oracle -/

/-- The cache of the random oracle of the challenge that a table of cells is: at a challenge,
the cell at its claim after its commitment. -/
def project (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) :
    (Asked F →ₒ F).QueryCache :=
  ⟨fun asked => cells (cellOf F asked)⟩

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- Two challenges at different claims or commitments are different cells. -/
theorem cellOf_injective : Function.Injective (cellOf F) := by
  rintro ⟨⟨g, h, u, v⟩, a, b⟩ ⟨⟨g', h', u', v'⟩, a', b'⟩ same
  simp only [cellOf, Prod.mk.injEq, EqualRatio.Claim.mk.injEq, List.cons.injEq,
    EqualRatio.Said.commitment.injEq, and_true] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := same
  rfl

omit [Field F] [Fintype F] [SampleableType F] in
/-- Storing a seed at the cell of a challenge stores it at the challenge in the cache that the
table is. -/
theorem project_cacheQuery
    (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache)
    (asked : Asked F) (seed : F) :
    project F (cells.cacheQuery (cellOf F asked) seed) =
      (project F cells).cacheQuery asked seed := by
  refine QueryCache.ext fun other => ?_
  by_cases same : other = asked
  · subst same
    simp [project]
  · have apart : cellOf F other ≠ cellOf F asked := fun equal => same (cellOf_injective F equal)
    simp [project, same, apart]

omit [Fintype F] in
/-- The carried state of a table is the model's world with nothing said or sent, whose random
oracle holds the cache that the table is. -/
theorem carry_eq (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) :
    carry F ((), ((), cells)) = stateOf F [] [] (project F cells) := rfl

/-! ## The referee -/

omit [Fintype F] in
/-- The run of the scheme's verifier under the model's world is the run of the verifier's
process at the claim and the proof under those worlds side by side. -/
theorem runs_verify (size : Nat) (tag : ByteArray) (g h u v a b z : F) :
    (model F).runs (scheme size).verify (scheme size).naturals
        (encodeAll (I).carrier [.bytes, claimG, proofG]
          (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ())) =
      (whole F).runIn (confine I _ (verifier F g h u v a b z)) := by
  show (whole F).runIn (confine I _
    (meaning I linkedVerify [] [.bytes tag, ofClaim F g h u v, ofProof F a b z])) = _
  rw [meaning_verify]

omit [Fintype F] [SampleableType F] in
/-- The challenge is answered by the model's world. -/
theorem asks_provided (g h u v a b : F) :
    within ([Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++
      (storeKeys vocabulary ++ ([challenge.key] ++ []))))) (asks F g h u v a b) = true := rfl

omit [Fintype F] in
/-- The verifier's process asks the challenge once and passes or rejects by the check. -/
theorem runIn_verifier (g h u v a b z : F) :
    (whole F).runIn (confine I _ (verifier F g h u v a b z)) =
      (whole F).handler ⟨asks F g h u v a b, asks_provided F g h u v a b⟩ >>= fun coin =>
        pure (if passes F g h u v a b coin z then .ok (.tuple []) else .error .reject) := by
  rw [verifier]
  refine (World.runIn_confine_perform_bind (whole F) (asks F g h u v a b) rfl _).trans ?_
  refine bind_congr fun coin => ?_
  split <;> simp

omit [Fintype F] in
open Classical in
/-- The verdict of the scheme's game from a carried table: the check at the random oracle's
answer, and no witness of the claim in the relation in code. -/
theorem verdict_code (size : Nat) (tag : ByteArray) (g h u v a b z : F)
    (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) :
    Prod.fst <$> (do
        let outcome ← (model F).runs (scheme size).verify (scheme size).naturals
          (encodeAll (I).carrier [.bytes, claimG, proofG]
            (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ()))
        pure (notRejected outcome && decide (¬ ∃ witnessed,
          relates I (goal size).relation (scheme size).naturals
            [encode (I).carrier claimG (g, h, u, v, ()), encode (I).carrier fieldG witnessed])) :
        StateT (model F).world.State ProbComp Bool).run (carry F ((), ((), cells))) =
      (fun drawn => passes F g h u v a b drawn.1 z && decide (¬ ∃ witnessed,
          relates I (goal size).relation (scheme size).naturals
            [encode (I).carrier claimG (g, h, u, v, ()), encode (I).carrier fieldG witnessed])) <$>
        ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run (project F cells) := by
  rw [runs_verify, runIn_verifier, carry_eq]
  have collapse : ∀ {σ α β γ : Type} (computation : StateT σ ProbComp α) (first : α → β)
      (second : β → γ) (state : σ),
      Prod.fst <$> ((computation >>= fun value => pure (first value)) >>= fun value =>
        pure (second value)).run state =
        (fun result => second (first result.1)) <$> computation.run state := by
    intros
    simp
  refine (collapse _ _ _ _).trans ?_
  refine (congrArg (_ <$> ·) (world_challenge F g h u v a b _ [] [] (project F cells))).trans ?_
  refine (Functor.map_map _ _ _).trans ?_
  refine congrArg (· <$> _) (funext fun drawn => ?_)
  dsimp only
  cases passes F g h u v a b drawn.1 z <;> rfl

omit [Fintype F] [SampleableType F] in
/-- The scheme's check in code is the protocol's check. -/
theorem passes_iff (g h u v a b c z : F) :
    passes F g h u v a b c z = true ↔ EqualRatio.checks F ⟨g, h, u, v⟩ ⟨a, b, c, z⟩ := by
  simp only [passes, same, times, plus, EqualRatio.checks, Bool.and_eq_true]
  exact ⟨fun ⟨first, second⟩ => ⟨of_decide_eq_true first, of_decide_eq_true second⟩,
    fun ⟨first, second⟩ => ⟨decide_eq_true first, decide_eq_true second⟩⟩

omit [Fintype F] [SampleableType F] in
/-- The relation in code holds of a claim and a value where the value is the multiple. -/
theorem relates_iff (g h u v x : F) :
    relates I linkedRelation [] [ofClaim F g h u v, ofField F x] ↔ u = x * g ∧ v = x * h := by
  rw [relates, meaning_relation, OracleComp.pure_inj]
  simp only [relatedBy, same, times, Val.bool.injEq, Bool.and_eq_true]
  exact ⟨fun ⟨first, second⟩ => ⟨of_decide_eq_true first, of_decide_eq_true second⟩,
    fun ⟨first, second⟩ => ⟨decide_eq_true first, decide_eq_true second⟩⟩

omit [Fintype F] in
open Classical in
/-- **The referee in code.** The verdict of the scheme's game from a carried table is drawn
from the table's cell at the claim after the commitment: the protocol's check at that seed,
and the claim not in the relation. -/
theorem referee_code (size : Nat) (tag : ByteArray) (g h u v a b z : F)
    (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) :
    Prod.fst <$> (do
        let outcome ← (model F).runs (scheme size).verify (scheme size).naturals
          (encodeAll (I).carrier [.bytes, claimG, proofG]
            (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ()))
        pure (notRejected outcome && decide (¬ ∃ witnessed,
          relates I (goal size).relation (scheme size).naturals
            [encode (I).carrier claimG (g, h, u, v, ()), encode (I).carrier fieldG witnessed])) :
        StateT (model F).world.State ProbComp Bool).run (carry F ((), ((), cells))) =
      (fun drawn => decide (EqualRatio.checks F ⟨g, h, u, v⟩ ⟨a, b, drawn.1, z⟩ ∧
          ¬ EqualRatio.related F ⟨g, h, u, v⟩ ())) <$>
        ((Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).randomOracle
          (cellOf F ((g, h, u, v), (a, b)))).run cells := by
  refine (verdict_code F size tag g h u v a b z cells).trans ?_
  rw [← randomOracle_run_map (project F) (cellOf F ((g, h, u, v), (a, b))) ((g, h, u, v), (a, b))
    (fun _ => rfl) (fun cache seed => project_cacheQuery F cache _ seed) cells, Functor.map_map]
  refine congrArg (· <$> _) (funext fun drawn => ?_)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr (passes_iff F g h u v a b drawn.1 z)
    (not_congr (exists_congr fun witnessed => relates_iff F g h u v witnessed))

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The protocol's extractor gives the claim's empty witness along every path. -/
theorem extract_keeps (claim : EqualRatio.Claim F)
    (path : Path (EqualRatio.Said F) Unit fun _ => F) :
    (EqualRatio.keeps F).extract claim path () () = some () := by
  show (some ()).bind (fun candidate => ((EqualRatio.keeps F).along claim [] path candidate).bind
    ((EqualRatio.keeps F).first claim)) = some ()
  rw [Option.bind_some, EqualRatio.keeps_along]
  rfl

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The replay of a commitment and a response asks the cell after the commitment once, and
gives the path and the transcript at its seed. -/
theorem replay_heard {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : List (EqualRatio.Said F) → m F) (a b z : F) :
    replay (EqualRatio.oneCoin F).draw cell (EqualRatio.hearing F) []
      [.commitment a b, .response z] =
      (fun seed => some ([.heard (.commitment a b), .coin () seed, .heard (.response z)],
        (⟨a, b, seed, z⟩ : EqualRatio.Transcript F))) <$> cell [.commitment a b] := by
  simp [replay, settle, EqualRatio.hearing, Hearing.blockFrom, EqualRatio.oneCoin]

omit [Fintype F] [DecidableEq F] in
/-- The replay of what a player of the scheme's game gives, as state restoration replays it. -/
theorem replay_heard_at {m : Type → Type} [Monad m] [LawfulMonad m] (tag : ByteArray)
    (g h u v a b z : F) (cell : List (EqualRatio.Said F) → m (EqualRatio.oneCoin F).Seed) :
    replay (EqualRatio.oneCoin F).draw cell ((EqualRatio.interaction F).hearing
        (heard F (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ())).1) []
      (heard F (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ())).2.1 =
      (fun seed => some ([.heard (.commitment a b), .coin () seed, .heard (.response z)],
        (⟨a, b, seed, z⟩ : EqualRatio.Transcript F))) <$> cell [.commitment a b] :=
  replay_heard F cell a b z

/-! ## The queries -/

omit [Fintype F] [SampleableType F] in
/-- An operation of the challenge is a node at a claim and a commitment. -/
theorem eq_asks (operation : Operation I)
    (isChallenge : within [challenge.key] operation = true) :
    ∃ g h u v a b, operation = asks F g h u v a b := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  have same := declaration_of_key challenge declaration naturals types admitted rfl isChallenge
  subst same
  have shape := admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨⟨-, noNaturals⟩, noTypes⟩, -⟩ := shape
  obtain rfl : naturals = [] := List.length_eq_zero_iff.mp noNaturals
  obtain rfl : types = [] := by
    cases types with
    | nil => rfl
    | cons => simp [admitsTypes, challenge] at noTypes
  obtain ⟨⟨g, h, u, v, ⟨⟩⟩, ⟨a, b, ⟨⟩⟩, ⟨⟩⟩ := arguments
  exact ⟨g, h, u, v, a, b, rfl⟩

omit [Fintype F] in
/-- A challenge, asked of the table as its cell, is answered as the model's world answers it
from the carried table. -/
theorem query_challenge (g h u v a b : F)
    (asked : within (model F).asked (asks F g h u v a b) = true)
    (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) :
    (fun result => (result.1.1, carry F (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (K := EqualRatio.Claim F × List (EqualRatio.Said F)) (Seed := F)
          ownDraws fun _ state => state) ((carried F ⟨asks F g h u v a b, asked⟩).run ())).run
          ((), cells) =
      (((model F).world.narrow (model F).asked_provided).handler ⟨asks F g h u v a b, asked⟩).run
        (carry F ((), ((), cells))) := by
  refine Eq.trans ?_ (world_challenge F g h u v a b (asks_provided F g h u v a b) [] []
    (project F cells)).symm
  rw [← randomOracle_run_map (project F) (cellOf F ((g, h, u, v), (a, b))) ((g, h, u, v), (a, b))
      (fun _ => rfl) (fun cache seed => project_cacheQuery F cache _ seed) cells]
  show (fun result : (F × Unit) ×
      (Unit × (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) =>
      (result.1.1, carry F (result.1.2, result.2))) <$>
      (simulateQ (tableWorld (K := EqualRatio.Claim F × List (EqualRatio.Said F)) (Seed := F)
          ownDraws fun _ state => state)
        ((liftM (simulateQ (⟨fun asked => liftM ((Restoring F).query (.inr (cellOf F asked)))⟩ :
            QueryImpl (Asked F →ₒ F) (OracleComp (Restoring F)))
          (liftM ((Asked F →ₒ F).query ((g, h, u, v), (a, b))))) : StateT Unit _ F).run ())).run
        ((), cells) = _
  simp only [simulateQ_spec_query, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    simulateQ_map, StateT.run_map, Functor.map_map]
  rw [tableWorld_run_inr, Functor.map_map]
  rfl

omit [Fintype F] in
/-- A sample, drawn by the player's own draws, is answered as the model's world answers it
from the carried table. -/
theorem query_sample (operation : Operation I) (asked : within (model F).asked operation = true)
    (notChallenge : ¬ within [challenge.key] operation = true)
    (cells : (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) :
    (fun result => (result.1.1, carry F (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (K := EqualRatio.Claim F × List (EqualRatio.Said F)) (Seed := F)
          ownDraws fun _ state => state) ((carried F ⟨operation, asked⟩).run ())).run
          ((), cells) =
      (((model F).world.narrow (model F).asked_provided).handler ⟨operation, asked⟩).run
        (carry F ((), ((), cells))) := by
  have key : operation.declaration.key = Core.sample.key := by
    simp only [within, Model.asked, model, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      at asked notChallenge
    exact asked.resolve_right notChallenge
  have inSample : within [Core.sample.key] operation = true := by simp [within, key]
  refine Eq.trans ?_ (world_sample F operation (by simp [within, key]) inSample [] []
    (project F cells)).symm
  have step : carried F ⟨operation, asked⟩ =
      liftM (liftComp (((drawing F).samples.handler ⟨operation, inSample⟩).run' ())
        (Restoring F)) := dite_eq_right notChallenge
  rw [step]
  show (fun result : ((restrict I (within [Core.sample.key])).Range ⟨operation, inSample⟩ ×
      Unit) × (Unit × (Cells (EqualRatio.Claim F) (EqualRatio.Said F) F).QueryCache) =>
      (result.1.1, carry F (result.1.2, result.2))) <$>
      (simulateQ (tableWorld (K := EqualRatio.Claim F × List (EqualRatio.Said F)) (Seed := F)
          ownDraws fun _ state => state)
        ((liftM (liftComp (((drawing F).samples.handler ⟨operation, inSample⟩).run'
            (drawing F).samples.initial) (Restoring F)) :
          StateT Unit _ ((restrict I (within [Core.sample.key])).Range ⟨operation, inSample⟩)).run
            ())).run ((), cells) = _
  simp only [StateT.run_monadLift, monadLift_self, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, simulateQ_tableWorld_ownDraws_liftComp, bind_map_left, StateT.run_pure,
    map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-! ## The joint -/

omit [Fintype F] in
/-- **The joint.** The advantage of a player of the scheme's game of soundness is the
advantage, in state restoration of the protocol, of the player that asks a cell for each
challenge and gives the claim, the commitment and the response as heard values. -/
theorem advantage_eq (size : Nat) (player : (game F size).Player) :
    (game F size).advantage player =
      (restored F).advantage fun input =>
        heard F <$> translated (carried F) () player input := by
  refine advantage_translated_map (carried F) () _ _ _ _ _ _ _ _ (heard F) 0 _ _
    (fun state : Unit × (Unit × (Table (EqualRatio.Claim F × List (EqualRatio.Said F))
      (EqualRatio.oneCoin F).Seed).QueryCache) => carry F state) ?setups ?queries ?referees player
  case setups => rfl
  case queries =>
    rintro ⟨operation, asked⟩ ⟨⟩ ⟨⟨⟩, cells⟩
    by_cases isChallenge : within [challenge.key] operation = true
    · obtain ⟨g, h, u, v, a, b, rfl⟩ := eq_asks F operation isChallenge
      exact query_challenge F g h u v a b asked cells
    · exact query_sample F operation asked isChallenge cells
  case referees =>
    -- The referee of state restoration replays the heard values from the table: it asks the
    -- cell after the commitment, which is what the referee in code draws from.
    rintro ⟨⟩ ⟨tag, ⟨g, h, u, v, ⟨⟩⟩, ⟨⟨a, b, ⟨⟩⟩, z, ⟨⟩⟩, ⟨⟩⟩ ⟨⟩ ⟨⟨⟩, cells⟩
    refine (referee_code F size tag g h u v a b z cells).trans ?_
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [replay_heard_at]
    erw [StateT.run_map, tableWorld_run_inr]
    have reshape : ∀ {A B C D E : Type} (computation : ProbComp A) (first : A → B)
        (second : B → C) (rest : C → ProbComp D) (outer : D → E),
        outer <$> ((second <$> first <$> computation) >>= rest) =
          computation >>= fun drawn => outer <$> rest (second (first drawn)) := by
      intros
      simp
    refine Eq.trans ?_ (reshape _ _ _ _ _).symm
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun drawn => Eq.trans ?_ (map_pure Prod.fst _).symm
    refine congrArg (pure : Bool → ProbComp Bool) (decide_eq_decide.mpr ?_)
    simp only [heard, EqualRatio.interaction, extract_keeps, cellOf, true_and,
      and_congr_right_iff]
    exact fun _ => not_congr ⟨fun held => ⟨(), held⟩, fun ⟨_, held⟩ => held⟩

/-! ## The budget -/

omit [Fintype F] in
/-- A challenge asks one cell. -/
theorem challenge_counted (operation : Operation I)
    (asked : within (model F).asked operation = true)
    (isChallenge : within [challenge.key] operation = true) :
    ((carried F ⟨operation, asked⟩).run ()).IsQueryBoundP
      (fun index : ℕ ⊕ (EqualRatio.Claim F × List (EqualRatio.Said F)) =>
        index.isRight = true) 1 := by
  obtain ⟨g, h, u, v, a, b, rfl⟩ := eq_asks F operation isChallenge
  show IsQueryBoundP ((liftM (simulateQ (⟨fun asked => liftM ((Restoring F).query
        (.inr (cellOf F asked)))⟩ : QueryImpl (Asked F →ₒ F) (OracleComp (Restoring F)))
      (liftM ((Asked F →ₒ F).query ((g, h, u, v), (a, b))))) : StateT Unit _ F).run ()) _ 1
  simp only [simulateQ_spec_query, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

omit [Fintype F] in
/-- A sample asks no cell. -/
theorem sample_uncounted (operation : Operation I)
    (asked : within (model F).asked operation = true)
    (notChallenge : ¬ within [challenge.key] operation = true) :
    ((carried F ⟨operation, asked⟩).run ()).IsQueryBoundP
      (fun index : ℕ ⊕ (EqualRatio.Claim F × List (EqualRatio.Said F)) =>
        index.isRight = true) 0 := by
  rw [show carried F ⟨operation, asked⟩ = _ from dite_eq_right notChallenge]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_isRight _) fun _ => trivial

omit [Fintype F] in
/-- The built player asks a cell for each challenge of the player, and nothing else that is
counted. -/
theorem within_restored (size : Nat) (budget : Budget) (player : (game F size).Player)
    (held : (game F size).within budget player) :
    (restored F).within (fun key => if key = cells then budget oracle else 0) fun input =>
      heard F <$> translated (carried F) () player input := by
  refine within_translated_map (carried F) () _ _ _ _ _ _ _ _ 0 0 _ _ budget _ ?matching
    (heard F) player held
  intro entry member
  simp only [List.map_nil, List.mem_singleton] at member
  subst member
  refine ⟨_, List.mem_singleton_self _, by simp, fun ⟨operation, asked⟩ own => ?_⟩
  obtain ⟨⟩ := own
  split
  · next isChallenge => exact challenge_counted F operation asked isChallenge
  · next notChallenge => exact sample_uncounted F operation asked notChallenge

/-- The game is bounded: a player that asks a number of challenges wins with at most that
number and one, over the size of the field. -/
theorem bounded (size : Nat) :
    (game F size).bounded fun budget =>
      ((budget (oracle) + 1 : Nat) : ENNReal) * ((1 : ENNReal) / Fintype.card F) :=
  fun budget player held => by
    rw [advantage_eq]
    have bound := (EqualRatio.sound F).stateRestoration (EqualRatio.oneCoin F) 1
      (EqualRatio.oneBlock F) _ (fun _ _ => le_rfl) _ _ (within_restored F size budget player held)
    refine bound.trans (le_of_eq ?_)
    simp [EqualRatio.oneCoin]

/-! ## The statement of the goal -/

/-- **The scheme is sound**: the statement of its goal, in the model. -/
theorem sound : GoalStatement (model F) (scheme (Fintype.card F)) ⟨0, Nat.zero_lt_one⟩ :=
  goalStatement_of_route (model F) (scheme (Fintype.card F)) ⟨0, Nat.zero_lt_one⟩
    (game := soundness (model F))
    (by simp [scheme, goal, property, Property.soundness, Property.completeness])
    (plays F _) (Route.ofBounded (bounded F _)) (fun _ => rfl) (fun _ => .nil)
    fun budget _ _ => by
      have positive : Fintype.card F ≠ 0 := Fintype.card_ne_zero
      refine ⟨((budget oracle : ENNReal) + (1 : ENNReal) / 1) * ((1 : ENNReal) / Fintype.card F), ?_, ?_⟩
      · simp [scheme, goal, errorAt, NatExpr.eval?, positive, oracle]
      · show ((budget oracle + 1 : Nat) : ENNReal) * _ ≤ _
        simp

end

end DemonstrandumTests.Security.EqualRatioSound
