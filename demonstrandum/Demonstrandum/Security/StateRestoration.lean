module

public import Demonstrandum.Security.Spec.StateRestoration
public import Demonstrandum.Security.Spec.Route
public import Demonstrandum.Security.BadCells
public import Demonstrandum.Security.TableRuns

/-!
# From round by round to state restoration

A lemma about a protocol is the round-by-round notion of its interaction, over uniform
coins. The route to state restoration is general: under the drawing of a model, a player
that asks cells of the table has no better chance than the errors of the cells it asks and
of the blocks of its own output. A cell at which the predicate does not go back is the only
way to win, since along a path with no such cell the predicate goes back from an accepted
end to a witness of the claim; and a cell is such with at most the ratio times the error of
its block, whatever the order in which cells are asked.

The statement bounds the error of a block by an error of the values heard before it, and
the bound is the ratio times the largest such error for each cell asked, and the errors of
the blocks of one path: an interaction with no table is the case of no cell asked, where
this is the sum of the errors of its rounds. The uniform statement follows: where no path
has more than a number of blocks and one number bounds the error of every block, the bound
is that number times the ratio, for each cell asked and each block of a path.

The proof reads the game as one computation, the player and then the referee's replay, run
against the probability library's random oracle, which draws a cell when it is first asked.
The library bounds an event of such a run, over keys of any type, by the expected cost of the
distinct keys asked, where every run against a table given at once that has the event asks a
key bad for that table, and a key is bad with at most its cost when its own cell is drawn
again with the others fixed (`prEvent_randomOracle_le_of_worstCaseCostBound`). A run is
finite, so the library restricts it to its finitely many possible keys and compares the cells
drawn as asked with a table drawn at once there. Here a cell is bad where the replay of its
values from the table reaches a block across which the predicate does not go back; the replay
to that block reads only cells of shorter values, so drawing the cell's own seed again leaves
it in place, and the record bounds the block over uniform coins. A cell costs the ratio times
the error of its values, so the player costs at most its number of cells times the largest
error, and the referee's replay at most the errors of one path.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Witness OutputWitness Candidate : Type}

/-- A run of the game of an interaction against a table given at once that the player wins
asks a cell that is bad for a round-by-round record: along the replay, the predicate holds at
the accepted end, and it would go back to a witness of the claim if no cell that the replay
reaches were bad. -/
theorem RoundByRound.badCell_of_wins [DecidableEq CoinType]
    [∀ type, SampleableType (Coin type)] [DecidableEq Claim] [DecidableEq Message]
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction relationIn relationOut back error)
    (drawing : Drawing CoinType Coin)
    (player : Unit → OracleComp (unifSpec + Cells Claim Message drawing.Seed)
      (Claim × List Message × (Output × OutputWitness)))
    (table : Claim × List Message → drawing.Seed)
    {run : (Bool × QueryLog (Cells Claim Message drawing.Seed)) ×
      (Cells Claim Message drawing.Seed).QueryCache}
    (found : run ∈ support (fixedTableLoggedRun (restorationExperiment drawing
      interaction.hearing (interaction.wins relationIn relationOut back.extract) player) table))
    (won : run.1.1 = true) :
    ∃ key ∈ freshKeysOfLog run.1.2, sound.badCell drawing.draw key table := by
  unfold restorationExperiment at found
  rw [fixedTableLoggedRun_bind] at found
  obtain ⟨playerRun, playerFound, rest⟩ := (mem_support_bind_iff _ _ _).mp found
  rw [support_map] at rest
  obtain ⟨refereeRun, refereeFound, rfl⟩ := rest
  have agrees : CacheAgrees table playerRun.2 :=
    CacheAgrees.of_mem_support_fixedTableLoggedRun _ table (fun _ _ empty => by simp at empty)
      playerFound
  obtain ⟨⟨⟨claim, heard, output, outputWitness⟩, playerLog⟩, playerCache⟩ := playerRun
  obtain ⟨replayRun, replayFound, rfl⟩ :=
    mem_support_fixedTableLoggedRun_bind_pure _ _ table _ refereeFound
  obtain ⟨replayed, asked⟩ := mem_support_fixedTableLoggedRun_replay drawing.draw table claim
    (interaction.hearing claim) [] heard agrees replayFound
  simp only at won
  rw [replayed, replay_id] at won
  show ∃ key ∈ freshKeysOfLog (playerLog ++ replayRun.1.2), sound.badCell drawing.draw key table
  cases reachedAt : Hearing.reach drawing.draw (fun heard => table (claim, heard))
      (interaction.hearing claim) [] heard with
  | none => simp [reachedAt] at won
  | some value =>
    obtain ⟨path, reached⟩ := value
    simp only [reachedAt, Option.bind_some, List.nil_append] at won
    cases settled : (settle (m := Id) drawing.draw (fun heard => table (claim, heard)) reached
        heard).run with
    | none => simp [settled] at won
    | some value =>
      obtain ⟨coins, after⟩ := value
      cases after with
      | done transcript =>
        simp only [settled, Interaction.wins, decide_eq_true_eq] at won
        obtain ⟨accepted, inRelation, noWitness⟩ := won
        obtain ⟨advanced, _⟩ := Hearing.reach_spec _ _ _ _ _ reachedAt
        obtain ⟨settledAdvance, _, _⟩ := settle_id_spec _ _ settled
        have whole : (interaction.hearing claim).advance (path ++ coins) =
            some (.done transcript) := by
          rw [Hearing.advance_append, advanced]
          exact settledAdvance
        obtain ⟨candidate, lastIs, holdsEnd⟩ :=
          sound.finish claim (path ++ coins) transcript output outputWitness whole accepted
            inRelation
        rcases sound.goesBack_or_badCell drawing.draw table claim heard reachedAt settled candidate
            holdsEnd with ⟨first, goesBack, holdsFirst⟩ | ⟨heardFirst, isPrefix, bad⟩
        · obtain ⟨witness, firstIs, witnessIn⟩ := sound.start claim first holdsFirst
          exact absurd ⟨witness, by simp [Backward.extract, lastIs, goesBack, firstIs], witnessIn⟩
            noWitness
        · refine ⟨(claim, heardFirst), ?_, bad⟩
          obtain ⟨pathFirst, reachedFirst, _, _, reachedFirstAt, coin, _⟩ := bad
          have taken := List.prefix_iff_eq_take.mp isPrefix
          have member := asked heardFirst.length pathFirst reachedFirst
            (by rw [← taken]; exact reachedFirstAt) coin
          rw [← taken, List.nil_append] at member
          rw [freshKeysOfLog_append]
          exact Finset.mem_union_right _ member
      | reject | hear _ | coin _ _ => simp [settled] at won

/-- The route from round by round to state restoration, for knowledge and so for soundness.
The error of a block is bounded by an error of the values heard before it, whatever the coins
before it were: a cell is asked at heard values, and a player may ask it before the cells of
the blocks before it. No player that asks a number of cells wins the game of the interaction
with the extractor of the backward maps with more than the ratio of the drawing times that
number of largest errors and the errors of the blocks of one path. -/
theorem RoundByRound.stateRestoration_of_errors [DecidableEq CoinType]
    [∀ type, SampleableType (Coin type)] [DecidableEq Claim] [DecidableEq Message]
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction relationIn relationOut back error)
    (drawing : Drawing CoinType Coin)
    (keyed : Claim → List Message → ENNReal)
    (below : ∀ claim path, error claim path ≤ keyed claim (Path.messages path))
    (largest : ENNReal) (atMost : ∀ claim heard, keyed claim heard ≤ largest)
    (along : ENNReal)
    (sums : ∀ claim, (interaction.hearing claim).errorsAtMost (keyed claim) [] along) :
    (interaction.stateRestoration drawing relationIn relationOut back.extract).bounded
      fun budget => drawing.ratio * ((budget cells : ENNReal) * largest + along) := by
  intro budget player within
  have bounded := within () (cells, Sum.isRight) List.mem_cons_self
  rw [Interaction.stateRestoration_advantage]
  refine (prEvent_randomOracle_le_of_worstCaseCostBound _ (· = true)
    (sound.badCell drawing.draw) (fun key => drawing.ratio * keyed key.1 key.2)
    ((budget cells : ENNReal) * (drawing.ratio * largest) + drawing.ratio * along) ?cost ?trace
    (sound.badCell_resampled drawing keyed below)).trans (le_of_eq ?arithmetic)
  case arithmetic => show _ = drawing.ratio * _; rw [mul_add, mul_left_comm]
  case cost =>
    unfold restorationExperiment
    refine WorstCaseCostBound.bind (worstCaseCostBound_of_isQueryBoundP (player ()) (budget cells)
      bounded _ _ fun key => mul_le_mul_right (atMost key.1 key.2) _) fun given => ?_
    exact (WorstCaseCostBound.bind (B := 0) (worstCaseCostBound_replay drawing.draw given.1 keyed
      drawing.ratio given.2.1 (interaction.hearing given.1) [] along (sums given.1))
      fun _ => by simp).mono (by simp)
  case trace =>
    exact fun table run found won => sound.badCell_of_wins drawing player table found won

mutual

/-- A hearing process of at most a number of blocks, each of error at most `largest`, has
errors of at most that number of them. -/
theorem Hearing.errorsAtMost_of_blocksAtMost (largest : ENNReal) :
    (hearing : Hearing Message CoinType Coin Transcript) → (heard : List Message) →
    (blocks : Nat) → hearing.blocksAtMost blocks →
    hearing.errorsAtMost (fun _ => largest) heard (blocks * largest)
  | .done _, _, _, _ => trivial
  | .reject, _, _, _ => trivial
  | .hear next, heard, blocks, within => fun message =>
    Hearing.errorsAtMost_of_blocksAtMost largest (next message) (heard ++ [message]) blocks
      (within message)
  | .coin _ _, _, 0, within => within.elim
  | .coin _ next, heard, blocks + 1, within =>
    ⟨blocks * largest, by rw [Nat.cast_succ, add_mul, one_mul, add_comm], fun value =>
      Hearing.errorsInside_of_blocksInside largest (next value) heard blocks (within value)⟩

/-- The same inside a block. -/
theorem Hearing.errorsInside_of_blocksInside (largest : ENNReal) :
    (hearing : Hearing Message CoinType Coin Transcript) → (heard : List Message) →
    (blocks : Nat) → hearing.blocksInside blocks →
    hearing.errorsInside (fun _ => largest) heard (blocks * largest)
  | .done _, _, _, _ => trivial
  | .reject, _, _, _ => trivial
  | .hear next, heard, blocks, within => fun message =>
    Hearing.errorsAtMost_of_blocksAtMost largest (next message) (heard ++ [message]) blocks
      (within message)
  | .coin _ next, heard, blocks, within => fun value =>
    Hearing.errorsInside_of_blocksInside largest (next value) heard blocks (within value)

end

/-- The same with one error for every block: no player that asks a number of cells wins with
more than that number and the blocks of a path, times the ratio of the drawing and the
largest error of a block. -/
theorem RoundByRound.stateRestoration [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    [DecidableEq Claim] [DecidableEq Message]
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction relationIn relationOut back error)
    (drawing : Drawing CoinType Coin)
    (blocks : Nat) (atMost : ∀ claim, (interaction.hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    (interaction.stateRestoration drawing relationIn relationOut back.extract).bounded
      fun budget => ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest) :=
  fun budget player within =>
    (sound.stateRestoration_of_errors drawing (fun _ _ => largest) below largest
      (fun _ _ => le_rfl) (blocks * largest) (fun claim =>
        Hearing.errorsAtMost_of_blocksAtMost largest _ [] blocks (atMost claim))
      budget player within).trans (le_of_eq (by
        show drawing.ratio * ((budget cells : ENNReal) * largest + (blocks : ENNReal) * largest) =
          ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest)
        rw [Nat.cast_add, ← add_mul, mul_left_comm]))

end

end Demonstrandum
