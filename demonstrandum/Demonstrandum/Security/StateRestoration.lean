module

public import Demonstrandum.Security.Spec.StateRestoration
public import Demonstrandum.Security.Spec.Route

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

SKELETON: the statements are real; the proof of the first is a hole, and the uniform one is
proved from it.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Witness OutputWitness Candidate : Type}

set_option warn.sorry false in
/-- The route from round by round to state restoration, for knowledge and so for soundness.
The error of a block is bounded by an error of the values heard before it, whatever the coins
before it were: a cell is asked at heard values, and a player may ask it before the cells of
the blocks before it. No player that asks a number of cells wins the game of the interaction
with the extractor of the backward maps with more than the ratio of the drawing times that
number of largest errors and the errors of the blocks of one path.

HOLE(security.stateRestoration): the proof. -/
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
      fun budget => drawing.ratio * ((budget cells : ENNReal) * largest + along) :=
  sorry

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
