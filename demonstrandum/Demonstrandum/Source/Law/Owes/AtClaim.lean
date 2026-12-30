module

public import Demonstrandum.Theory.Compose.Seq

/-!
# The error of two parts in sequence, where the second starts at no coin

`seqError_le_of_start`: at every claim and path the error of the two is at most a bound of both.
-/

namespace Demonstrandum.Source.Law

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]

theorem seqError_le_of_start {Claim First Middle Second Output : Type}
    {first : Interaction Message CoinType Coin Claim First Middle} {output : Claim → First → Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {former : Claim → Path Message CoinType Coin → ENNReal}
    {latter : Middle → Path Message CoinType Coin → ENNReal} {largest : ENNReal}
    (formerBelow : ∀ claim path, former claim path ≤ largest)
    (latterBelow : ∀ claim path, latter claim path ≤ largest)
    (start : ∀ claim, (second.hearing claim).atCoin = false) (claim : Claim)
    (path : Path Message CoinType Coin) :
    first.seqError output second former latter claim path ≤ largest := by
  unfold Interaction.seqError
  split
  · exact latterBelow _ _
  · refine le_of_le_of_eq (add_le_add (formerBelow claim path)
      (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)) (add_zero _)
    rw [start]
    exact le_rfl

end

end Demonstrandum.Source.Law
