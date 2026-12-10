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

The statement here is the uniform one: where no path has more than a number of blocks and
one number bounds the error of every block, the bound is that number times the ratio, for
each cell asked and each block of a path.

SKELETON: the statement is real; its proof is a hole.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Witness OutputWitness Candidate : Type}

set_option warn.sorry false in
/-- The route from round by round to state restoration, for knowledge and so for soundness:
no player that asks a number of cells wins the game of the interaction with the extractor of
the backward maps with more than that number and the blocks of a path, times the ratio of
the drawing and the largest error of a block.

HOLE(security.stateRestoration): the proof. -/
theorem RoundByRound.stateRestoration [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    [DecidableEq Claim] [DecidableEq Message]
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction relationIn relationOut back error)
    (drawing : Drawing Message CoinType Coin)
    (blocks : Nat) (atMost : ∀ claim, (interaction.hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    (interaction.stateRestoration drawing relationIn relationOut back.extract).bounded
      fun budget => ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest) :=
  sorry

end

end Demonstrandum
