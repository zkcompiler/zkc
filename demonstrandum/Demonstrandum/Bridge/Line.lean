module

public import Demonstrandum.Bridge.Restoration
public import Demonstrandum.Theory.Line.Verifier
import Demonstrandum.Theory.Line.Route

/-!
# A check on hashed lines

For every public-coin interaction with a round-by-round record of soundness: a check in
code that, at whatever the random function holds, is the verifier of the line
(`lineScore`), is won with at most the bound of state restoration. The interaction, the
number of its blocks, the format of a line and the drawing of coins from a seed are free;
of the line only that it is written injectively is used.

The hypothesis `same` is the whole of what is asked of code: an equation between its check
and the theory's verifier, at every input and every cache. `Frames.guarded_score` gives the
theory's side of it for a reader of frames.

This bounds the game of the claims beside strings that searches a check; the game of soundness
of a scheme's verifier is not bounded here. Its bound and the statement of its goal go through
the deployed route at the trivial provider (`Demonstrandum.Bridge.Deployed`), and the entry of
that game at a table of one service, which is owed there, is the step that takes the cache of
the model's service to the reads of this check (`lineScore_project`).

SKELETON: real.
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

end

end Demonstrandum
