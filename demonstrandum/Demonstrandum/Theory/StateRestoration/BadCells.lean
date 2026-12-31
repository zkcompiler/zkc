module

public import Demonstrandum.Theory.StateRestoration.TableRuns
import VCVio.OracleComp.QueryTracking.RandomOracle.TableProjection

/-!
# The cells at which a round-by-round predicate does not go back

A cell of the table is bad for a round-by-round record, at a table given at once, where the
replay of its values from the table reaches a block, and the predicate holds after the coins
drawn from the cell's seed for some candidate that does not go back to one at which it holds
before them. Whether a cell is bad reads its own seed only at its block: the replay that
reaches the block reads the cells of shorter values.

Two laws make the route. Along a replay that the verifier accepts with an output in the
relation, the predicate goes back from the end to a witness of the claim, or a cell that the
replay reaches is bad (`RoundByRound.goesBack_or_badCell`): a heard value keeps the predicate,
and a block that is not bad keeps it too. And a cell is bad, its own seed drawn uniformly and
every other cell fixed, with at most the ratio of the drawing times the error of the values
heard before its block (`RoundByRound.badCell_resampled`), since the replay to the block does
not move with that seed and the record bounds the block over uniform coins. A run of the game
against a table given at once that the player wins asks a bad cell
(`RoundByRound.badCell_of_wins`): the replay of the referee asks every cell that it reaches at a
block.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Witness OutputWitness Candidate Seed : Type}
  [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {interaction : Interaction Message CoinType Coin Claim Transcript Output}
  {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
  {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
  {error : Claim → Path Message CoinType Coin → ENNReal}

@[expose] public section

/-- The predicate of a record does not go back across the coins of a block after a path: it
holds after them for some candidate, and that candidate taken back across them is no candidate
at which it holds before them. This is the event that the record bounds over uniform coins. -/
def RoundByRound.escapes (sound : RoundByRound interaction relationIn relationOut back error)
    (claim : Claim) (path coins : Path Message CoinType Coin) : Prop :=
  ∃ candidate, sound.holds claim (path ++ coins) candidate ∧
    ¬ ∃ before, back.along claim path coins candidate = some before ∧
      sound.holds claim path before

/-- A cell of the table is bad for a record at a table given at once: the replay of its values
from the table reaches a block, and the predicate does not go back across the coins drawn from
the cell's seed. -/
def RoundByRound.badCell (sound : RoundByRound interaction relationIn relationOut back error)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (key : Claim × List Message) (table : Claim × List Message → Seed) : Prop :=
  ∃ path reached coins after,
    Hearing.reach draw (fun heard => table (key.1, heard)) (interaction.hearing key.1) [] key.2 =
      some (path, reached) ∧
    reached.atCoin = true ∧ Hearing.blockFrom draw 0 reached (table key) = some (coins, after) ∧
    sound.escapes key.1 path coins

end

public section

/-- Across the block at a place that the replay of heard values reaches, the predicate goes
back, or the cell of those values is bad. -/
theorem RoundByRound.block_goesBack_or_badCell
    (sound : RoundByRound interaction relationIn relationOut back error)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (table : Claim × List Message → Seed) (claim : Claim) (heard : List Message)
    {path coins : Path Message CoinType Coin}
    {reached after : Hearing Message CoinType Coin Transcript}
    (reachedAt : Hearing.reach draw (fun heard => table (claim, heard)) (interaction.hearing claim)
      [] heard = some (path, reached))
    (settled : (settle (m := Id) draw (fun heard => table (claim, heard)) reached heard).run =
      some (coins, after))
    (candidate : Candidate) (holds : sound.holds claim (path ++ coins) candidate) :
    (∃ before, back.along claim path coins candidate = some before ∧
      sound.holds claim path before) ∨ sound.badCell draw (claim, heard) table := by
  rw [settle_id] at settled
  split at settled
  · rename_i coin
    by_cases escaped : sound.escapes claim path coins
    · exact Or.inr ⟨path, reached, coins, after, reachedAt, coin, settled, escaped⟩
    · by_contra neither
      exact escaped ⟨candidate, holds, fun goesBack => neither (Or.inl goesBack)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj settled)
    exact Or.inl ⟨candidate, rfl, by simpa using holds⟩

/-- Along the replay of heard values from a table given at once, to a block and across it, the
predicate goes back from the end to the empty path, or the cell of some values heard first is
bad. -/
theorem RoundByRound.goesBack_or_badCell
    (sound : RoundByRound interaction relationIn relationOut back error)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (table : Claim × List Message → Seed) (claim : Claim) (heard : List Message) :
    ∀ {path coins : Path Message CoinType Coin}
      {reached after : Hearing Message CoinType Coin Transcript},
    Hearing.reach draw (fun heard => table (claim, heard)) (interaction.hearing claim) [] heard =
      some (path, reached) →
    (settle (m := Id) draw (fun heard => table (claim, heard)) reached heard).run =
      some (coins, after) →
    ∀ candidate, sound.holds claim (path ++ coins) candidate →
    (∃ first, back.along claim [] (path ++ coins) candidate = some first ∧
      sound.holds claim [] first) ∨
    ∃ heardFirst, heardFirst <+: heard ∧ sound.badCell draw (claim, heardFirst) table := by
  induction heard using List.reverseRecOn with
  | nil =>
    intro path coins reached after reachedAt settled candidate holds
    simp only [Hearing.reach, Option.some.injEq, Prod.mk.injEq] at reachedAt
    obtain ⟨rfl, rfl⟩ := reachedAt
    rcases sound.block_goesBack_or_badCell draw table claim [] (by rfl) settled candidate holds
      with ⟨first, goesBack, holdsFirst⟩ | bad
    · exact Or.inl ⟨first, by simpa using goesBack, holdsFirst⟩
    · exact Or.inr ⟨[], List.prefix_refl _, bad⟩
  | append_singleton heard message earlier =>
    intro path coins reached after reachedAt settled candidate holds
    have unfolded := reachedAt
    rw [Hearing.reach_concat] at unfolded
    obtain ⟨⟨pathBefore, reachedBefore⟩, reachedBeforeAt, step⟩ := Option.bind_eq_some_iff.mp
      unfolded
    simp only [List.nil_append] at step
    split at step
    · rename_i coinsBefore next settledBefore
      simp only [Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      rcases sound.block_goesBack_or_badCell draw table claim (heard ++ [message]) reachedAt
        settled candidate holds with ⟨afterHeard, goesBack, holdsAfterHeard⟩ | bad
      · obtain ⟨beforeHeard, stepBack, holdsBeforeHeard⟩ :=
          sound.heard claim (pathBefore ++ coinsBefore) message afterHeard holdsAfterHeard
        rcases earlier reachedBeforeAt settledBefore beforeHeard holdsBeforeHeard with
          ⟨first, goesBackFirst, holdsFirst⟩ | ⟨heardFirst, isPrefix, bad⟩
        · refine Or.inl ⟨first, ?_, holdsFirst⟩
          rw [Backward.along_append, List.nil_append, goesBack, Option.bind_some,
            Backward.along_append, List.nil_append, Backward.along_singleton, stepBack,
            Option.bind_some, goesBackFirst]
        · exact Or.inr ⟨heardFirst, isPrefix.trans (List.prefix_append _ _), bad⟩
      · exact Or.inr ⟨heard ++ [message], List.prefix_refl _, bad⟩
    · exact absurd step (by simp)

/-- A cell is bad, its own seed drawn uniformly and every other cell fixed, with at most the
ratio of the drawing times an error of the values heard before its block that bounds the
record's error of each path that hears them. -/
theorem RoundByRound.badCell_resampled [DecidableEq Claim] [DecidableEq Message]
    (sound : RoundByRound interaction relationIn relationOut back error)
    (drawing : Drawing CoinType Coin) (keyed : Claim → List Message → ENNReal)
    (below : ∀ claim path, error claim path ≤ keyed claim (Path.messages path))
    (key : Claim × List Message) (table : Claim × List Message → drawing.Seed) :
    Pr{let seed ← $ᵗ drawing.Seed}[
      sound.badCell drawing.draw key (Function.update table key seed)] ≤
      drawing.ratio * keyed key.1 key.2 := by
  have unmoved : ∀ seed, Hearing.reach drawing.draw
      (fun heard => Function.update table key seed (key.1, heard))
      (interaction.hearing key.1) [] key.2 =
      Hearing.reach drawing.draw (fun heard => table (key.1, heard))
        (interaction.hearing key.1) [] key.2 := fun seed =>
    Hearing.reach_congr drawing.draw _ _ _ fun heard shorter => by
      have other : (key.1, heard) ≠ key := fun same => by
        rw [← same] at shorter
        simp at shorter
      exact Function.update_of_ne other seed table
  simp only [RoundByRound.badCell, unmoved, Function.update_self]
  cases reachedAt : Hearing.reach drawing.draw (fun heard => table (key.1, heard))
      (interaction.hearing key.1) [] key.2 with
  | none =>
    rw [prEvent_eq_zero_of_forall_not _ _ fun _ found => by
      obtain ⟨_, _, _, _, impossible, _⟩ := found
      exact absurd impossible (by simp)]
    exact zero_le
  | some value =>
    obtain ⟨path, reached⟩ := value
    obtain ⟨advanced, heard⟩ := Hearing.reach_spec drawing.draw _ _ _ _ reachedAt
    by_cases coin : reached.atCoin = true
    · calc Pr{let seed ← $ᵗ drawing.Seed}[∃ path' reached' coins after,
              some (path, reached) = some (path', reached') ∧ reached'.atCoin = true ∧
              Hearing.blockFrom drawing.draw 0 reached' seed = some (coins, after) ∧
              sound.escapes key.1 path' coins]
          ≤ Pr{let seed ← $ᵗ drawing.Seed}[∃ coins after,
              Hearing.blockFrom drawing.draw 0 reached seed = some (coins, after) ∧
              sound.escapes key.1 path coins] :=
            prEvent_mono _ _ _ fun seed found => by
              obtain ⟨path', reached', coins, after, same, _, drawn, escaped⟩ := found
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
              exact ⟨coins, after, drawn, escaped⟩
        _ ≤ drawing.ratio * Pr{let drawn ← reached.block}[sound.escapes key.1 path drawn.1] :=
            drawing.within reached coin _
        _ ≤ drawing.ratio * error key.1 path :=
            mul_le_mul_right (sound.bound key.1 path reached advanced coin) _
        _ ≤ drawing.ratio * keyed key.1 key.2 := by
            rw [← heard]
            exact mul_le_mul_right (below key.1 path) _
    · rw [prEvent_eq_zero_of_forall_not _ _ fun _ found => by
        obtain ⟨_, _, _, _, same, atCoin, _⟩ := found
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj same)
        exact coin atCoin]
      exact zero_le

/-- A run of the game of an interaction against a table given at once that the player wins
asks a cell that is bad for a round-by-round record: along the replay, the predicate holds at
the accepted end, and it would go back to a witness of the claim if no cell that the replay
reaches were bad. -/
theorem RoundByRound.badCell_of_wins [DecidableEq Claim] [DecidableEq Message]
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
  have agrees : playerRun.2.AgreesWithFn (.ofFn table) :=
    agreesWithFn_of_mem_support_fixedTableLoggedRun _ table (fun _ _ empty => by simp at empty)
      playerFound
  obtain ⟨⟨⟨claim, heard, output, outputWitness⟩, playerLog⟩, playerCache⟩ := playerRun
  rw [bind_pure_comp, fixedTableLoggedRun_map, support_map] at refereeFound
  obtain ⟨replayRun, replayFound, rfl⟩ := refereeFound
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

end

end Demonstrandum
