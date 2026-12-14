module

public import Demonstrandum.Bridge.Restoration
public import Demonstrandum.Bridge.Goal
public import Demonstrandum.Theory.Line.Verifier
import Demonstrandum.Theory.Line.Route
import Demonstrandum.Bridge.Verdict

/-!
# From a record of soundness to a verifier on hashed lines

For every public-coin interaction with a round-by-round record of soundness: a check in
code that, at whatever the random function holds, is the verifier of the line
(`lineScore`), is won with at most the bound of state restoration. The interaction, the
number of its blocks, the format of a line and the drawing of coins from a seed are free;
of the line only that it is written injectively is used.

The hypothesis `same` is the whole of what is asked of code: an equation between its check
and the theory's verifier, at every input and every cache. `Frames.guarded_score` gives the
theory's side of it for a reader of frames.

For a verifier that is the meaning of a program the equation has one form, and it reaches
the statement of a goal. `OracleTable.sound_of_reads` takes the run of the scheme's
verifier, read as no rejection, with no relation and no player in it, as the acceptance of
the line (`lineAccepts`). That gives the bound of the game in which the verifier does not
reject a false claim, and so the bound of the game of soundness, which a player wins only by
an acceptance. `OracleTable.goal_of_reads` adds what a goal states: its property, its inputs,
no reduction and the value of its error, and concludes the statement of the goal. So one
equation about a verifier's run is all that stands between a record of soundness and the
statement. The equation reads no rejection, so a stop of the verifier where the line rejects
breaks it, whatever the game of soundness makes of a stop.

SKELETON: real. Owed: that equation for the generic verifier of a description, whose run
reads frames and hashes lines; here it is a hypothesis.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [∀ type, SampleableType (Coin type)]
  {Claim Transcript X : Type} [DecidableEq X]

/-- What a submission in code reads as in the game of the claims beside strings: a proof
that did not read as messages is a string that is no claim. -/
@[expose] def lineSubmission (write : Claim × List Message → X)
    (input : Claim × Option (List Message)) : (Claim ⊕ X) × List Message × Unit × Unit :=
  match input.2 with
  | some heard => (.inl input.1, heard, (), ())
  | none => (.inr (write (input.1, [])), [], (), ())

/-- The verifier of a line, at the cache of strings that a table of cells gives, is the
score of state restoration at what the submission reads as. -/
theorem lineScore_project [DecidableEq Claim] [DecidableEq Message]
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

/-- The game of soundness of a verifier in code, from the one equation of its run: the run of
the verifier at what a player gives, from the state of a cache, does not reject exactly where
the verifier of the line accepts what was read of it. The equation bounds the game in which the
verifier does not reject a false claim, and each of its bounds is one of the game of
soundness. -/
theorem OracleTable.sound_of_reads {v : Vocabulary} [DecidableEq Claim] [DecidableEq Message]
    [DecidableEq CoinType] (drawing : Drawing CoinType Coin) (a : OracleTable v X drawing.Seed)
    (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ given, valid (read given).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim given.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ given cache,
      (notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ given)).run' (a.state cache) =
      lineAccepts interaction drawing write (read given) cache) :
    (a.model.sound verify relation naturals claim proof witness).bounded fun budget =>
      ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  classical
  refine a.model.sound_bounded_of_unrejected ?_
  refine a.line_bound interaction valid sound blocks atMost largest below drawing write canonical
    installed read _ ?_
  intro given cache
  rw [lineScore_eq, ← reads given cache]
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, Functor.map_map,
    StateT.run_map]
  simp [map_eq_bind_pure_comp, related given]


/-- The statement of a goal of soundness with no reduction and no constructed algorithm, of a
checked scheme with no setup, from the one equation of the generated verifier's run and the
value of the goal's error. -/
theorem OracleTable.goal_of_reads {v : Vocabulary} [DecidableEq Claim] [DecidableEq Message]
    [DecidableEq CoinType] (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} (generated : scheme.verifier v = some verify)
    (bare : scheme.setupStage = none)
    {claim proof witness : GroundTy}
    (inputs : scheme.inputs v = some ⟨claim, proof, witness⟩)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ given, valid (read given).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation scheme.relation scheme.naturals
          [encode a.model.interpretation.carrier claim given.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ given cache,
      (notRejected <$> a.model.runs verify scheme.naturals
        (encodeAll a.model.interpretation.carrier _ given)).run' (a.state cache) =
      lineAccepts interaction drawing write (read given) cache)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) ≤ bound) :
    GoalStatement a.model scheme position := by
  have bounded := a.sound_of_reads drawing installed verify scheme.relation
    scheme.naturals claim proof witness interaction valid sound blocks atMost largest below write
    canonical read related reads
  refine goalStatement_of_route a.model scheme position (template := soundness)
    (by rw [property]; simp [Demonstrandum.property, Property.soundness, Property.completeness])
    (fun budget => soundness_of_generated a.model scheme generated bare inputs _ budget)
    (fun _ => by rw [unconstructed]; simp) (Route.ofBounded bounded)
    (fun _ _ => by rw [alone]; rfl) (fun _ => by rw [alone]; exact .nil)
    fun budget _ _ => stated budget

end

end Demonstrandum
