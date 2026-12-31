module

public import Demonstrandum.Bridge.Goal.Generated
public import Demonstrandum.Bridge.Table.OracleTable
public import Demonstrandum.Statement.GoalStatement
public import Demonstrandum.Theory.Line.Verifier
public import Demonstrandum.Theory.Route
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.Table.Restoration
import Demonstrandum.Theory.Line.Route

/-!
# From the run of a verifier on hashed lines to the statement of its goal

The coins of a verifier on hashed lines come from one random function, asked at the line of the
claim and the messages heard before a block. The interaction that it runs, the number of its
blocks, the reading of what it is given, the format of a line and the drawing of coins from a
seed are free; of the line only that it is written injectively is used.

`OracleTable.line_bound`: a check in code that, at whatever the random function holds, is the
verifier of the line (`lineScore`) is won with at most the bound of state restoration of the
interaction, where the interaction has a record of soundness. A string that is no line is the
cell of a claim of its own beside the real ones (`Interaction.besideRaw`), so every string that a
player asks is a cell of that game, and no player is built.

`OracleTable.goal_of_reads`: a goal of soundness of a scheme follows from one equation of the
run of its generated verifier, that it accepts as the line's verifier does (`lineAccepts`), a
record of soundness of the interaction, and the value of the goal's error.

SKELETON: real for soundness. Where a scheme has kinds of oracle messages, its goal follows by the
rules of their commitments (`Demonstrandum.Opening.goal_of_deployed`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript X : Type}

/-! ## The bound of a check that is the verifier of a line -/

section Bound

variable [DecidableEq X] [∀ type, SampleableType (Coin type)]

/-- What a submission in code reads as in the game of the claims beside strings: a proof
that did not read as messages is a string that is no claim. -/
@[expose] def lineSubmission (write : Claim × List Message → X)
    (input : Claim × Option (List Message)) : (Claim ⊕ X) × List Message × Unit × Unit :=
  match input.2 with
  | some heard => (.inl input.1, heard, (), ())
  | none => (.inr (write (input.1, [])), [], (), ())

/-- The verifier of a line, at the cache of strings that a table of cells gives, is the
score of state restoration at what the submission reads as. -/
private theorem lineScore_project [DecidableEq Claim] [DecidableEq Message]
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (drawing : Drawing CoinType Coin) {write : Claim × List Message → X}
    (canonical : Function.Injective write) (valid : Claim → Prop)
    (input : Claim × Option (List Message))
    (cache : (Cells (Claim ⊕ X) Message drawing.Seed).QueryCache) :
    lineScore interaction drawing write valid input
        (OracleTable.project (linePlace write) cache) =
      (interaction.besideRaw X).replayScore drawing
        (fun claim (_ : Unit) => Sum.elim valid (fun _ => True) claim)
        (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin (Claim ⊕ X)).extract
        (lineSubmission write input) cache := by
  obtain ⟨claim, _ | heard⟩ := input
  · simp [lineScore, lineSubmission, Interaction.replayScore, Interaction.besideRaw, replay,
      settle]
  · simp only [lineScore, lineSubmission, Interaction.replayScore, Interaction.besideRaw,
      Sum.elim_inl]
    rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := fun before =>
      tableWorld (K := (Claim ⊕ X) × List Message) ownDraws (fun _ s => s)
        (.inr (.inl claim, before)))]
    have step : ∀ (before : List Message)
        (state : Unit × (Cells (Claim ⊕ X) Message drawing.Seed).QueryCache),
        Prod.map id (fun state : Unit × (Cells (Claim ⊕ X) Message drawing.Seed).QueryCache =>
            OracleTable.project (linePlace write) state.2) <$>
          (tableWorld (K := (Claim ⊕ X) × List Message) ownDraws
            (fun _ s => s) (.inr (.inl claim, before))).run state =
          ((X →ₒ drawing.Seed).randomOracle (write (claim, before))).run
            (OracleTable.project (linePlace write) state.2) := by
      rintro before ⟨⟨⟩, table⟩
      rw [tableWorld_run_inr, ← randomOracle_run_map (OracleTable.project (linePlace write))
        (.inl claim, before) (write (claim, before))
        (fun table => by
          change table (linePlace write (write (claim, before))) = _
          rw [linePlace_write canonical])
        (fun table seed => by
          have stored := OracleTable.project_store (linePlace write) (linePlace_injective write)
            table (write (claim, before)) seed
          rwa [linePlace_write canonical] at stored)]
      rw [Functor.map_map]
      rfl
    have key := map_run_simulateQ_eq_of_query_map_eq
      (⟨fun before => tableWorld (K := (Claim ⊕ X) × List Message) ownDraws (fun _ s => s)
        (.inr (.inl claim, before))⟩ :
          QueryImpl (Table (List Message) drawing.Seed)
            (StateT (Unit × (Cells (Claim ⊕ X) Message drawing.Seed).QueryCache) ProbComp))
      (⟨fun before => (X →ₒ drawing.Seed).randomOracle (write (claim, before))⟩ :
          QueryImpl (Table (List Message) drawing.Seed)
            (StateT (X →ₒ drawing.Seed).QueryCache ProbComp))
      (fun state : Unit × (Cells (Claim ⊕ X) Message drawing.Seed).QueryCache =>
        OracleTable.project (linePlace write) state.2) step
      (replay drawing.draw
        (fun before => (liftM ((Table (List Message) drawing.Seed).query before) :
          OracleComp (Table (List Message) drawing.Seed) drawing.Seed))
        (interaction.hearing claim) [] heard) ((), cache)
    erw [← key, Functor.map_map]
    refine congrArg (· <$> _) (funext fun result => ?_)
    rcases result with ⟨_ | ⟨path, transcript⟩, state⟩
    · rfl
    · simp only [lineOutcome, Interaction.wins, Sum.elim_inl]
      rw [Backward.unit_extract]
      exact decide_eq_decide.mpr (by simp)

/-- Every public-coin interaction with a record of soundness: a check in code that is the
verifier of the line is won with at most the bound of state restoration, the blocks of one
proof added to what the player asks. -/
theorem OracleTable.line_bound {v : Vocabulary} {A : Type} [DecidableEq Claim]
    [DecidableEq Message] [DecidableEq CoinType]
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun claim (_ : Unit) => valid claim)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ claim, (interaction.hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest)
    (drawing : Drawing CoinType Coin) (write : Claim × List Message → X)
    (canonical : Function.Injective write)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (read : A → Claim × Option (List Message))
    (check : A → StateT a.model.world.State ProbComp Bool)
    (same : ∀ input cache, (check input).run' (a.state cache) =
      lineScore interaction drawing write valid (read input) cache) :
    (a.model.search check).bounded fun budget =>
      ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  refine a.restoration_bound drawing (sound.besideRaw (X := X)) blocks ?_ largest ?_
    installed (linePlace write) (linePlace_injective write)
    (fun input => lineSubmission write (read input)) check ?_
  · rintro (claim | raw)
    · exact atMost claim
    · simp [Interaction.besideRaw, Hearing.blocksAtMost]
  · rintro (claim | raw) path
    · exact below claim path
    · simp
  · intro input cache
    rw [same]
    exact lineScore_project interaction drawing canonical valid (read input) cache

end Bound

/-! ## The goal of a verifier on hashed lines -/

section Goal

variable {v : Vocabulary} [DecidableEq X] [DecidableEq Message] [DecidableEq Claim]
  [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]

/-- **The statement of a goal of a verifier on hashed lines.** A goal of soundness with no
reduction and no constructed algorithm, of a checked scheme with no setup, from the one equation
of the generated verifier's run, a record of soundness of the interaction, and the value of the
goal's error. -/
theorem OracleTable.goal_of_reads (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    {deployment : Deployment} (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} {claim proof witness : GroundTy}
    (programs : scheme.GeneratedVerifier v deployment verify ⟨claim, proof, witness⟩)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation scheme.relation scheme.naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (accepts <$> a.model.runs verify scheme.naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) ≤ bound) :
    GoalStatement deployment a.model scheme position := by
  classical
  have bounded : (a.model.sound verify scheme.relation scheme.naturals claim proof
      witness).bounded fun budget =>
        ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
    refine OracleTable.line_bound interaction valid sound blocks atMost largest below drawing
      write canonical a installed read _ ?_
    intro given cache
    rw [lineScore_eq, ← reads given cache]
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, Functor.map_map,
      StateT.run_map]
    simp [map_eq_bind_pure_comp, related given, inRelation]
  exact goalStatement_of_route a.model scheme position (template := soundness)
    (by rw [property]; simp [Demonstrandum.property, Property.soundness, Property.completeness])
    (fun budget => by
      rw [unconstructed]
      exact soundness_of_generated a.model scheme programs.generated programs.bare
        programs.convention budget)
    (fun _ => by rw [unconstructed]; simp) (Route.ofBounded bounded)
    (fun _ _ => by rw [alone]; rfl) (fun _ => by rw [alone]; exact .nil)
    fun budget _ _ => stated budget

end Goal

end

end Demonstrandum
