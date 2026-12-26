module

public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Compose.Seq
public import Demonstrandum.Theory.Transport.Slots

/-!
# A hearing that draws no coin permits every type of coin

The coins that a hearing draws are each of a type that is ok, and at most a width of them in a block
(`Hearing.permitsWithin`). A hearing that draws no coin permits every type, at every width
(`Hearing.permitsWithin_of_blocksAtMost_zero`).
-/

namespace Demonstrandum

@[expose] public section

/-- **A hearing that draws no coin permits every type**, at every width and every count of coins
left in the open block. -/
theorem Hearing.permitsWithin_of_blocksAtMost_zero {Message CoinType Transcript : Type}
    {Coin : CoinType → Type} {ok : CoinType → Prop} {width : Nat} :
    (hearing : Hearing Message CoinType Coin Transcript) → hearing.blocksAtMost 0 →
      {remaining : Nat} → hearing.permitsWithin ok width remaining
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear next, coinless, _ => fun message =>
    Hearing.permitsWithin_of_blocksAtMost_zero (next message) (coinless message)
  | .coin _ _, coinless, _ => coinless.elim

end

end Demonstrandum
