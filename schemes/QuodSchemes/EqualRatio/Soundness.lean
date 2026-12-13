module

public import Demonstrandum.Bridge.Goal
public import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Theory.Line.Route
import Demonstrandum.Bridge.Worlds
public import Demonstrandum.Theory.StateRestoration.Bound
public import Demonstrandum.Theory.Interaction.Drawing
public import QuodSchemes.EqualRatio.Protocol
public import QuodSchemes.EqualRatio.Services

/-!
# Soundness of equal ratio

A player of the code game is carried to state restoration. A challenge
becomes the cell at the claim and commitment. A private draw uses no cell.
The simulation preserves the referee's verdict and gives the claimed bound
at the exact query count, including repeated requests to a cached cell.
-/

namespace QuodSchemes.EqualRatio.Soundness

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (carrier same times plus)
open QuodLibrary.Hash (challenge Asked)

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-! ## The game of soundness at the scheme -/

/-- The game of soundness of the scheme's verifier and the goal's relation in the model. -/
noncomputable def game (size : Nat) : Game :=
  (model F).sound (scheme size).verify (goal size).relation (scheme size).naturals claimG proofG
    fieldG

omit [Fintype F] in
/-- The theory's game of soundness at the scheme and its goal is that game. -/
theorem plays (size : Nat) :
    soundness (model F) (scheme size) (goal size) = some (game F size) := rfl

/-! ## The game carried onto state restoration -/

/-- What a player of the game gives, as what a player of state restoration gives: the claim,
the commitment and the response as heard values, and no output. -/
def heard (values : ByteArray × (F × F × F × F × Unit) × ((F × F × Unit) × F × Unit) × Unit) :
    Protocol.Claim F × List (Protocol.Said F) × (Unit × Unit) :=
  (⟨values.2.1.1, values.2.1.2.1, values.2.1.2.2.1, values.2.1.2.2.2.1⟩,
    [.commitment values.2.2.1.1.1 values.2.2.1.1.2.1, .response values.2.2.1.2.1], ((), ()))

open Protocol in
/-- The cell of state restoration that a challenge is: at the claim, after the commitment. -/
def cellOf (asked : Asked F) : Claim F × List (Said F) :=
  (⟨asked.1.1, asked.1.2.1, asked.1.2.2.1, asked.1.2.2.2⟩, [.commitment asked.2.1 asked.2.2])

/-- The oracles of state restoration of the protocol: a player's own draws and the cells. -/
abbrev Restoring := unifSpec + Cells (Protocol.Claim F) (Protocol.Said F) F

/-- What a player of the game asks, as what a player of state restoration asks: a challenge
is the cell at its claim after its commitment, and a sample is a draw of the player's own. -/
noncomputable def carried : QueryImpl (restrict (interpretation F) (within (model F).asked))
    (StateT Unit (OracleComp (Restoring F))) :=
  ⟨fun operation =>
    if isChallenge : within [challenge.key] operation.val = true then
      let input := (port F).project ⟨operation.val, isChallenge⟩
      liftM (cast input.property <$> (liftM ((Restoring F).query (.inr (cellOf F input.val))) :
        OracleComp (Restoring F) F))
    else
      liftM (liftComp (((model F).sampling.samples.handler ⟨operation.val, by
        have either := operation.property
        simp only [within, playerKeys, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.or_eq_true] at either isChallenge ⊢
        exact either.resolve_right isChallenge⟩).run' ()) (Restoring F))⟩

omit [Fintype F] in
theorem carry_challenge (g h u v a b : F)
    (asked : within (model F).asked (asks F g h u v a b) = true) :
    (carried F ⟨asks F g h u v a b, asked⟩).run () =
      (fun coin => (coin, ())) <$>
        (liftM ((Restoring F).query (.inr (cellOf F ((g, h, u, v), (a, b))))) :
          OracleComp (Restoring F) F) := by
  change (liftM (id <$> (liftM ((Restoring F).query (.inr (cellOf F ((g, h, u, v), (a, b))))) :
    OracleComp (Restoring F) F)) : StateT Unit (OracleComp (Restoring F)) F).run () = _
  simp only [id_map, StateT.run_monadLift, monadLift_self, bind_pure_comp]

/-- The state of the model's world that a state of state restoration is: the random oracle
of the challenge holds what the cells after a commitment hold, and nothing else was touched. -/
noncomputable def carry (state : Unit × (Unit × (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache)) :
    (model F).world.State :=
  (model F).state [] [] ((challengeService F).single ⟨fun asked => state.2.2 (cellOf F asked)⟩)

/-- The game of state restoration of the protocol, of what a player of the scheme's game
gives. -/
noncomputable def restored : Game :=
  (Protocol.interaction F).stateRestoration (Drawing.oneCoin F) (Protocol.related F)
    (fun _ (_ : Unit) => True) (Protocol.keeps F).extract

/-! ## The cells as the cache of the random oracle -/

/-- The cache of the random oracle of the challenge that a table of cells is: at a challenge,
the cell at its claim after its commitment. -/
def project (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    (Asked F →ₒ F).QueryCache :=
  ⟨fun asked => cells (cellOf F asked)⟩

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- Two challenges at different claims or commitments are different cells. -/
theorem cellOf_injective : Function.Injective (cellOf F) := by
  rintro ⟨⟨g, h, u, v⟩, a, b⟩ ⟨⟨g', h', u', v'⟩, a', b'⟩ same
  simp only [cellOf, Prod.mk.injEq, Protocol.Claim.mk.injEq, List.cons.injEq,
    Protocol.Said.commitment.injEq, and_true] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := same
  rfl

omit [Field F] [Fintype F] [SampleableType F] in
/-- Storing a seed at the cell of a challenge stores it at the challenge in the cache that the
table is. -/
theorem project_cacheQuery
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache)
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
theorem carry_eq (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    carry F ((), ((), cells)) = stateOf F [] [] (project F cells) := rfl

/-! ## The referee -/

omit [Fintype F] in
open Classical in
/-- The verdict of the scheme's game from a carried table: the check at the random oracle's
answer, and no witness of the claim in the relation in code. -/
theorem verdict_code (size : Nat) (tag : ByteArray) (g h u v a b z : F)
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    Prod.fst <$> (do
        let outcome ← (model F).runs (scheme size).verify (scheme size).naturals
          (encodeAll (carrier F) [.bytes, claimG, proofG]
            (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ()))
        pure (notRejected outcome && decide (¬ ∃ witnessed,
          relates (interpretation F) (goal size).relation (scheme size).naturals
            [encode (carrier F) claimG (g, h, u, v, ()), encode (carrier F) fieldG witnessed])) :
        StateT (model F).world.State ProbComp Bool).run (carry F ((), ((), cells))) =
      (fun drawn => passes F g h u v a b drawn.1 z && decide (¬ ∃ witnessed,
          relates (interpretation F) (goal size).relation (scheme size).naturals
            [encode (carrier F) claimG (g, h, u, v, ()), encode (carrier F) fieldG witnessed])) <$>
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
    passes F g h u v a b c z = true ↔ Protocol.checks F ⟨g, h, u, v⟩ ⟨a, b, c, z⟩ := by
  simp only [passes, same, times, plus, Protocol.checks, Bool.and_eq_true]
  exact ⟨fun ⟨first, second⟩ => ⟨of_decide_eq_true first, of_decide_eq_true second⟩,
    fun ⟨first, second⟩ => ⟨decide_eq_true first, decide_eq_true second⟩⟩

omit [Fintype F] in
open Classical in
/-- **The referee in code.** The verdict of the scheme's game from a carried table is drawn
from the table's cell at the claim after the commitment: the protocol's check at that seed,
and the claim not in the relation. -/
theorem referee_code (size : Nat) (tag : ByteArray) (g h u v a b z : F)
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    Prod.fst <$> (do
        let outcome ← (model F).runs (scheme size).verify (scheme size).naturals
          (encodeAll (carrier F) [.bytes, claimG, proofG]
            (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ()))
        pure (notRejected outcome && decide (¬ ∃ witnessed,
          relates (interpretation F) (goal size).relation (scheme size).naturals
            [encode (carrier F) claimG (g, h, u, v, ()), encode (carrier F) fieldG witnessed])) :
        StateT (model F).world.State ProbComp Bool).run (carry F ((), ((), cells))) =
      (fun drawn => decide (Protocol.checks F ⟨g, h, u, v⟩ ⟨a, b, drawn.1, z⟩ ∧
          ¬ Protocol.related F ⟨g, h, u, v⟩ ())) <$>
        ((Cells (Protocol.Claim F) (Protocol.Said F) F).randomOracle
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
theorem extract_keeps (claim : Protocol.Claim F)
    (path : Path (Protocol.Said F) Unit fun _ => F) :
    (Protocol.keeps F).extract claim path () () = some () := by
  show (some ()).bind (fun candidate => ((Protocol.keeps F).along claim [] path candidate).bind
    ((Protocol.keeps F).first claim)) = some ()
  rw [Option.bind_some, Protocol.keeps_along]
  rfl

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The replay of a commitment and a response asks the cell after the commitment once, and
gives the path and the transcript at its seed. -/
theorem replay_heard {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : List (Protocol.Said F) → m F) (a b z : F) :
    replay (Drawing.oneCoin F).draw cell (Protocol.hearing F) []
      [.commitment a b, .response z] =
      (fun seed => some ([.heard (.commitment a b), .coin () seed, .heard (.response z)],
        (⟨a, b, seed, z⟩ : Protocol.Transcript F))) <$> cell [.commitment a b] := by
  simp [replay, settle, Protocol.hearing, Hearing.blockFrom, Drawing.oneCoin]

omit [Fintype F] [DecidableEq F] in
/-- The replay of what a player of the scheme's game gives, as state restoration replays it. -/
theorem replay_heard_at {m : Type → Type} [Monad m] [LawfulMonad m] (tag : ByteArray)
    (g h u v a b z : F) (cell : List (Protocol.Said F) → m (Drawing.oneCoin F).Seed) :
    replay (Drawing.oneCoin F).draw cell ((Protocol.interaction F).hearing
        (heard F (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ())).1) []
      (heard F (tag, (g, h, u, v, ()), ((a, b, ()), z, ()), ())).2.1 =
      (fun seed => some ([.heard (.commitment a b), .coin () seed, .heard (.response z)],
        (⟨a, b, seed, z⟩ : Protocol.Transcript F))) <$> cell [.commitment a b] :=
  replay_heard F cell a b z

/-! ## The queries -/

omit [Fintype F] [SampleableType F] in
/-- An operation of the challenge is a node at a claim and a commitment. -/
theorem eq_asks (operation : Operation (interpretation F))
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
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    (fun result => (result.1.1, carry F (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (K := Protocol.Claim F × List (Protocol.Said F)) (Seed := F)
          ownDraws fun _ state => state) ((carried F ⟨asks F g h u v a b, asked⟩).run ())).run
          ((), cells) =
      (((model F).world.narrow (model F).asked_provided).handler ⟨asks F g h u v a b, asked⟩).run
        (carry F ((), ((), cells))) := by
  refine Eq.trans ?_ (world_challenge F g h u v a b (asks_provided F g h u v a b) [] []
    (project F cells)).symm
  rw [← randomOracle_run_map (project F) (cellOf F ((g, h, u, v), (a, b))) ((g, h, u, v), (a, b))
      (fun _ => rfl) (fun cache seed => project_cacheQuery F cache _ seed) cells]
  rw [carry_challenge]
  erw [simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map,
    tableWorld_run_inr, Functor.map_map, Functor.map_map]
  rfl

omit [Fintype F] in
/-- A sample, drawn by the player's own draws, is answered as the model's world answers it
from the carried table. -/
theorem query_sample (operation : Operation (interpretation F))
    (asked : within (model F).asked operation = true)
    (notChallenge : ¬ within [challenge.key] operation = true)
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    (fun result => (result.1.1, carry F (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (K := Protocol.Claim F × List (Protocol.Said F)) (Seed := F)
          ownDraws fun _ state => state) ((carried F ⟨operation, asked⟩).run ())).run
          ((), cells) =
      (((model F).world.narrow (model F).asked_provided).handler ⟨operation, asked⟩).run
        (carry F ((), ((), cells))) := by
  have key : operation.declaration.key = Core.sample.key := by
    simp only [within, playerKeys,
      List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      at asked notChallenge
    exact asked.resolve_right notChallenge
  have inSample : within [Core.sample.key] operation = true := by simp [within, key]
  refine Eq.trans ?_ (world_sample F operation ((model F).asked_provided _ asked) inSample [] []
    (project F cells)).symm
  have step : carried F ⟨operation, asked⟩ =
      liftM (liftComp (((drawing F).samples.handler ⟨operation, inSample⟩).run' ())
        (Restoring F)) := dite_eq_right notChallenge
  rw [step]
  show (fun result : ((restrict (interpretation F) (within [Core.sample.key])).Range ⟨operation, inSample⟩ ×
      Unit) × (Unit × (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) =>
      (result.1.1, carry F (result.1.2, result.2))) <$>
      (simulateQ (tableWorld (K := Protocol.Claim F × List (Protocol.Said F)) (Seed := F)
          ownDraws fun _ state => state)
        ((liftM (liftComp (((drawing F).samples.handler ⟨operation, inSample⟩).run'
            (drawing F).samples.initial) (Restoring F)) :
          StateT Unit _ ((restrict (interpretation F) (within [Core.sample.key])).Range ⟨operation, inSample⟩)).run
            ())).run ((), cells) = _
  simp only [StateT.run_monadLift, monadLift_self, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, simulateQ_tableWorld_ownDraws_liftComp, bind_map_left, StateT.run_pure,
    map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-! ## Translating a player to the state restoration game -/

omit [Fintype F] in
/-- The advantage of a player of the scheme's game of soundness is the
advantage, in state restoration of the protocol, of the player that asks a cell for each
challenge and gives the claim, the commitment and the response as heard values. -/
theorem advantage_eq (size : Nat) (player : (game F size).Player) :
    (game F size).advantage player =
      (restored F).advantage fun input =>
        heard F <$> translated (carried F) () player input := by
  refine advantage_translated_map (carried F) () _ _ _ _ _ _ _ _ (heard F) 0 _ _
    (fun state : Unit × (Unit × (Table (Protocol.Claim F × List (Protocol.Said F))
      (Drawing.oneCoin F).Seed).QueryCache) => carry F state) ?setups ?queries ?referees player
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
    simp only [heard, Protocol.interaction, extract_keeps, cellOf, true_and,
      and_congr_right_iff]
    exact fun _ => not_congr ⟨fun held => ⟨(), held⟩, fun ⟨_, held⟩ => held⟩

/-! ## The budget -/

omit [Fintype F] in
/-- A challenge asks one cell. -/
theorem challenge_counted (operation : Operation (interpretation F))
    (asked : within (model F).asked operation = true)
    (isChallenge : within [challenge.key] operation = true) :
    ((carried F ⟨operation, asked⟩).run ()).IsQueryBoundP
      (fun index : ℕ ⊕ (Protocol.Claim F × List (Protocol.Said F)) =>
        index.isRight = true) 1 := by
  obtain ⟨g, h, u, v, a, b, rfl⟩ := eq_asks F operation isChallenge
  erw [carry_challenge F g h u v a b asked, isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

omit [Fintype F] in
/-- A sample asks no cell. -/
theorem sample_uncounted (operation : Operation (interpretation F))
    (asked : within (model F).asked operation = true)
    (notChallenge : ¬ within [challenge.key] operation = true) :
    ((carried F ⟨operation, asked⟩).run ()).IsQueryBoundP
      (fun index : ℕ ⊕ (Protocol.Claim F × List (Protocol.Said F)) =>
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
  refine ⟨_, List.mem_singleton_self _, le_rfl, fun ⟨operation, asked⟩ own => ?_⟩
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
    have bound := (Protocol.sound F).stateRestoration (Drawing.oneCoin F) 1
      (Protocol.oneBlock F) _ (fun _ _ => le_rfl) _ _ (within_restored F size budget player held)
    refine bound.trans (le_of_eq ?_)
    simp [Drawing.oneCoin]

/-! ## The statement of the goal -/

/-- Soundness for the declared verifier at the approved installation. -/
theorem sound : statement F request ⟨0, Nat.zero_lt_two⟩ := by
  refine (statement_iff F _ _).mpr ⟨rfl, ?_⟩
  exact
    goalStatement_of_route (model F) (scheme (Fintype.card F)) ⟨0, Nat.zero_lt_two⟩
      (game := soundness (model F))
      (by simp [scheme, goal, property, Property.soundness, Property.completeness])
      (plays F _) (Route.ofBounded (bounded F _)) (fun _ => rfl) (fun _ => .nil)
      fun budget _ _ => by
        have positive : Fintype.card F ≠ 0 := Fintype.card_ne_zero
        refine ⟨((budget oracle : ENNReal) + (1 : ENNReal) / 1) * ((1 : ENNReal) / Fintype.card F), ?_, ?_⟩
        · simp [scheme, goal, errorAt, ratioTerms, NatExpr.eval?, positive, oracle]
        · show ((budget oracle + 1 : Nat) : ENNReal) * _ ≤ _
          simp

end

end QuodSchemes.EqualRatio.Soundness
