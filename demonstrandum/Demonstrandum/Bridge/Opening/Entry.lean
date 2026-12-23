module

public import Demonstrandum.Bridge.Opening.Charges
public import Demonstrandum.Bridge.Goal.Generated
public import Demonstrandum.Bridge.Goal.Route

/-! # The entry of a deployed verifier

A table of services at a valid assembly and with its classes and its cells apart gives, from a
player of a verifier's game of soundness, a player of the interface's game over wire messages:
within the budget counted, and with an advantage no larger wherever the run of the verifier
accepts at most as often as its proof on the line of wire messages (`entry_le`). For a verifier
given by its process semantics, the advantage is no larger under the same condition
(`execution_le`), and both give routes with no added loss (`ServiceTable.entry`,
`ServiceTable.executionRoute`). A route from the game of soundness through the game over wire
messages to the end, at a generated verifier and within the goal's error, states the goal
(`goal_of_closed`).

SKELETON: real.
-/

@[expose] public section

/-! ## The replay at a table beside another state -/

namespace Demonstrandum

open OracleSpec OracleComp

/-- The replay of a hearing at the cells of a table in a world that keeps another state beside
the table, at keys of the values heard: the replay at the table alone, with the other state kept
as it was. -/
theorem replay_tableWorld_at {κ σ K Seed Message CoinType Transcript : Type}
    {Coin : CoinType → Type} [DecidableEq K] [SampleableType Seed]
    {others : OracleSpec.{0, 0} κ} (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (key : List Message → K)
    (hearing : Hearing Message CoinType Coin Transcript) (before said : List Message)
    (state : σ) (table : (Table K Seed).QueryCache) :
    (replay draw (fun heard => tableWorld world (fun _ (state : σ) => state) (.inr (key heard)))
        hearing before said).run (state, table) =
      (fun result => (result.1, (state, result.2))) <$>
        (replay draw (fun heard => (Table K Seed).randomOracle (key heard)) hearing before
          said).run table := by
  rw [replay_eq_simulateQ (m := StateT (σ × (Table K Seed).QueryCache) ProbComp),
    replay_eq_simulateQ (m := StateT (Table K Seed).QueryCache ProbComp)
      (cell := fun heard => (Table K Seed).randomOracle (key heard))]
  refine (map_run_simulateQ_eq_of_query_map_eq (m := ProbComp) _ _
    (fun table => (state, table)) (fun heard table => ?_) _ table).symm
  change Prod.map id _ <$> ((Table K Seed).randomOracle (key heard)).run table =
    (tableWorld world (fun _ (state : σ) => state) (.inr (key heard))).run (state, table)
  rw [tableWorld_run_inr]
  rfl

end Demonstrandum

/-! ## An entry inequality for the process semantics of a verifier -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

/-- The states of a list of hash services at the empty cache are the initial state of their
installed ideals together. -/
theorem HashService.start {v : Vocabulary} {I : Interpretation v} (hs : List (HashService I)) :
    states hs ∅ = (Ideal.together (installed hs)).initial := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    exact congrArg (fun s => ((∅ : (h.Input →ₒ h.Digest).QueryCache), s)) ih

/-- The carry of a table of services at the empty caches is the initial state of its model's
world. -/
theorem ServiceTable.carry_empty {v : Vocabulary} {X Seed : Type}
    [DecidableEq X] [SampleableType Seed] (a : ServiceTable v X Seed) :
    a.carry ((), ∅, ∅) = a.model.world.initial := by
  unfold carry state
  dsimp only
  erw [HashService.start]
  rfl

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]

open Classical in
/-- The search game for a verifier given by its process semantics. -/
noncomputable def verifierGame (model : Model v)
    (verify : List (Val model.interpretation.carrier) →
      StateT model.world.State ProbComp (Except Ending (Val model.interpretation.carrier)))
    (relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.search fun (given : ElAll model.interpretation.carrier [.bytes, claim, proof]) => do
    let outcome ← verify (encodeAll model.interpretation.carrier _ given)
    pure (accepts outcome &&
      decide (¬ ∃ witnessed : El model.interpretation.carrier witness,
        inRelation model.interpretation relation naturals claim witness given.2.1 witnessed))

/-- **The entry of a verifier given by its process semantics**: at a valid assembly, where the run
of `verify` accepts at most as often as its proof is accepted on the line of wire messages, at
every two caches, and where `valid` holds of the claim read exactly where a witness is related to
it, the advantage of every player of `verifierGame` is at most the advantage of the table's player
in the interface's game over wire messages. -/
theorem execution_le (drawing : Drawing CoinType Coin) (a : ServiceTable v X drawing.Seed)
    (installed : a.assembly.valid = true)
    (verify : List (Val a.model.interpretation.carrier) →
      StateT a.model.world.State ProbComp (Except Ending (Val a.model.interpretation.carrier)))
    (relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((accepts <$> verify
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P wire line drawing a.prim.randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    let source := verifierGame a.model verify relation naturals claim proof witness
    let target := P.overWire drawing a.prim.randomOracle ∅ (HashService.classes a.hashes) valid
      wire line
    ∀ player,
      source.advantage player ≤ target.advantage (a.toPlayer read player) := by
  intro source target player
  refine advantage_translated_map_le a.handler () _ _ _ _ _ _ _ _
    (fun submitted => ((read submitted).1, (read submitted).2.getD [], ())) 0 _ _ a.carry
    ?_ ?_ ?_ player
  · exact congrArg (fun s => (pure (((), ()), s) : ProbComp _)) a.carry_empty
  · rintro ⟨op, asked⟩ ⟨⟩ ⟨hashCache, lineCache⟩
    exact a.step installed _ (fun _ _ => by split <;> rfl) op asked hashCache lineCache
  · classical
    rintro ⟨⟩ given ⟨⟩ ⟨hashCache, lineCache⟩
    have bound := reads given (OracleTable.project id lineCache) hashCache
    have decided : (decide ¬∃ witnessed : El a.model.interpretation.carrier witness,
        inRelation a.model.interpretation relation naturals claim witness given.2.1
          witnessed) = decide ¬ valid (read given).1 :=
      decide_eq_decide.mpr (not_congr (related given).symm)
    simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure] at bound ⊢
    rw [decided]
    generalize read given = submitted at bound ⊢
    obtain ⟨stated, input⟩ := submitted
    by_cases holds : valid stated
    · simp [holds]
    · simp only [holds, not_false_eq_true, decide_true, Bool.and_true]
      refine le_trans (le_of_eq ?_) (le_trans bound ?_)
      · simp only [StateT.run'_eq, StateT.run_map, Functor.map_map, bind_pure_comp]
        rfl
      · cases input with
        | none => simp [wireAccepts]
        | some said =>
          refine le_of_eq ?_
          simp only [Option.getD_some, StateT.run_get, pure_bind]
          rw [replay_tableWorld_at (drawsAnd a.prim.randomOracle) drawing.draw
            (fun before => line.write (stated, before)) (wire stated) [] said hashCache
            lineCache]
          simp only [wireAccepts, StateT.run'_eq, map_bind, bind_map_left]
          refine congrArg prEvent (bind_congr fun replayed => ?_)
          rcases replayed with ⟨_ | ⟨path, transcript⟩, table'⟩
          · simp
          · simp [StateT.run_mk, Opening.Rules.verdict, holds]

end Demonstrandum.Opening

/-! ## Entry for a verifier resolved by the model -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]

/-- **The entry of a deployed verifier**: where its run accepts at most as often as its
proof is accepted on the line of wire messages, at every two caches, a player of its game of
soundness gives one of the interface's game over wire messages, within the budget counted and
with no loss. The primitive is that of all the hashes of the table, and each is counted under its
own class. The classes and the cells have distinct names. -/
theorem entry_le (drawing : Drawing CoinType Coin) (a : ServiceTable v X drawing.Seed)
    (apart : (cells :: a.hashes.map (·.counted)).Nodup) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P wire line drawing a.prim.randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    let source := a.model.sound verify relation naturals claim proof witness
    let target := P.overWire drawing a.prim.randomOracle ∅ (HashService.classes a.hashes) valid
      wire line
    (∀ budget player, source.within budget player →
      target.within (a.counts budget) (a.toPlayer read player)) ∧
    ∀ budget player, source.within budget player →
      source.advantage player ≤ target.advantage (a.toPlayer read player) := by
  exact ⟨a.player_within drawing apart verify relation naturals claim proof witness P wire
    line valid read, fun _ player _ =>
      execution_le drawing a installed (a.model.runs verify naturals)
        relation naturals claim proof witness P wire line valid read related reads player⟩

end Demonstrandum.Opening

/-! ## Consuming a route after both of its targets are discharged -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

/-- **The goal from a closed route**: at a goal of soundness with no reductions and no
construction, and at a generated verifier `verify`, a route from the game of soundness to a game
`wireGame` and a route from `wireGame` with no target, whose substitution has at every budget an
error at most the goal's, state the goal. -/
theorem goal_of_closed {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} {claim proof witness : GroundTy}
    (programs : scheme.GeneratedVerifier v deployments verify ⟨claim, proof, witness⟩)
    {wireGame : Game}
    (entry : Route (model.sound verify scheme.relation scheme.naturals claim proof witness)
      [wireGame])
    (deployed : Route wireGame [])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        (entry.substitute deployed).error budget [] ≤ value) :
    GoalStatement deployments model scheme position :=
  goalStatement_of_route model scheme position (template := soundness)
    (by rw [property]; simp [Demonstrandum.property, Property.soundness, Property.completeness])
    (fun budget => by
      rw [unconstructed]
      exact soundness_of_generated model scheme programs.generated programs.bare
        programs.convention budget)
    (fun _ => by rw [unconstructed]; simp)
    (entry.substitute deployed)
    (fun _ _ => by rw [alone]; rfl) (fun _ => by rw [alone]; exact .nil)
    fun budget _ _ => stated budget

end Demonstrandum.Opening

/-! ## Entry as a route with zero added loss -/

namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]

/-- **The entry of a deployed verifier as a route**: at the premises of `entry_le`, the route from
the game of soundness to the interface's game over wire messages, by the table's player within its
counts, with no added loss. -/
noncomputable def entry (drawing : Drawing CoinType Coin) (a : ServiceTable v X drawing.Seed)
    (apart : (cells :: a.hashes.map (·.counted)).Nodup) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P wire line drawing a.prim.randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    Route (a.model.sound verify relation naturals claim proof witness)
      [P.overWire drawing a.prim.randomOracle ∅ (HashService.classes a.hashes) valid wire line] :=
  let result := entry_le drawing a apart installed verify relation naturals claim proof witness
    P wire line valid read related reads
  Route.added ⟨a.toPlayer read, a.counts, result.1⟩ (fun _ => 0) fun b p held => by
    rw [add_zero]
    exact result.2 b p held

end Demonstrandum.Opening.ServiceTable

/-! ## Entry from the operational semantics -/

namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]

/-- **The entry of a verifier given by its process semantics as a route**: at the premises of
`execution_le` and with the cells and the classes apart, the route from `verifierGame` to the
interface's game over wire messages, by the table's player within its counts, with no added
loss. -/
noncomputable def executionRoute (drawing : Drawing CoinType Coin)
    (a : ServiceTable v X drawing.Seed)
    (apart : (cells :: a.hashes.map (·.counted)).Nodup)
    (installed : a.assembly.valid = true)
    (verify : List (Val a.model.interpretation.carrier) →
      StateT a.model.world.State ProbComp (Except Ending (Val a.model.interpretation.carrier)))
    (relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((accepts <$> verify
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P wire line drawing a.prim.randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    Route (verifierGame a.model verify relation naturals claim proof witness)
      [P.overWire drawing a.prim.randomOracle ∅ (HashService.classes a.hashes) valid wire line] :=
  -- The player and its budget do not depend on the referee: the budget theorem's verifier is
  -- given as `relation`, which it does not read.
  Route.added ⟨a.toPlayer read, a.counts,
    a.player_within drawing apart relation relation naturals claim proof witness
      P wire line valid read⟩ (fun _ => 0) fun _ player _ => by
        rw [add_zero]
        exact execution_le drawing a installed verify relation naturals claim proof
          witness P wire line valid read related reads player

end Demonstrandum.Opening.ServiceTable

end
