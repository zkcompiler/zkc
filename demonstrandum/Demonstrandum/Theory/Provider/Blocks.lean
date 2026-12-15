module

public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Compose.Seq
public import Demonstrandum.Theory.Transport.Slots

/-!
# The coins of an interaction compiled at the tree provider

The coins of an interaction compiled at a provider are those of the interaction: the opening phase
of the tree provider hears openings and draws no coin.

The coins that a hearing draws, each of a type that is ok and at most a width of them in a block
(`Hearing.permitsWithin`), are carried from the hearing at names to the compiled hearing: a
hearing at names, positioned, permits the same at every representation of handles
(`Hearing.positioned_permitsWithin`), and a hearing that draws no coin permits every type
(`Hearing.permitsWithin_of_blocksAtMost_zero`), as the opening phase does
(`Hearing.reading_blocksAtMost_zero`, `hearEach_blocksAtMost_zero`).
-/

namespace Demonstrandum

@[expose] public section

/-! ## A hearing at names at two representations of handles -/

section Positioned

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View : Type}
  {First Second : Label → Type} [∀ label, Inhabited (First label)]

/-- A value heard with a handle of the second representation, with the default handle of the
first in its place. -/
def Heard.defaulted : Heard Plain Label Second → Heard Plain Label First :=
  Heard.mapHandle fun _ _ => default

theorem Heard.defaulted_named (count : Nat) (message : Heard Plain Label Second) :
    (Heard.defaulted (First := First) message).named count = message.named count := by
  cases message <;> rfl

theorem Heard.defaulted_handles_length (message : Heard Plain Label Second) :
    (Heard.handles [Heard.defaulted (First := First) message]).length =
      (Heard.handles [message]).length := by
  cases message <;> rfl

/-- **The coins of a hearing at names, positioned, do not depend on the representation of
handles**: where its coins are of types that are ok, at most a width of them in a block, positioned
at a table of the first representation, so are they positioned at a table of the second of the
same length. -/
theorem Hearing.positioned_permitsWithin {ok : CoinType → Prop} {width : Nat} :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    (first : Handles Label First) → (second : Handles Label Second) →
    first.length = second.length → {remaining : Nat} →
    (hearing.positioned first).permitsWithin ok width remaining →
      (hearing.positioned second).permitsWithin ok width remaining
  | .done _, _, _, _, _, _ => trivial
  | .reject, _, _, _, _, _ => trivial
  | .hear next, first, second, same, _, held => fun message => by
    have kept : (Hearing.positioned (first ++ Heard.handles [Heard.defaulted message])
        (next ((Heard.defaulted (First := First) message).named first.length))).permitsWithin ok
          width width :=
      held (Heard.defaulted message)
    rw [Heard.defaulted_named, same] at kept
    exact Hearing.positioned_permitsWithin _ _ _
      (by simp only [List.length_append, Heard.defaulted_handles_length, same]) kept
  | .coin _ _, _, _, _, 0, held => held
  | .coin _ next, first, second, same, _ + 1, held =>
    ⟨held.1, fun value => Hearing.positioned_permitsWithin (next value) first second same
      (held.2 value)⟩

end Positioned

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

/-! ## The opening phase of the tree provider -/

section Opening

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type}

/-- A hearing that allows no block, read through a reader of other values, allows none. -/
theorem Hearing.reading_blocksAtMost_zero {Other : Type} (read : Other → Option Message) :
    (hearing : Hearing Message CoinType Coin Transcript) → hearing.blocksAtMost 0 →
      (hearing.reading read).blocksAtMost 0
  | .done _, _ => trivial
  | .reject, _ => trivial
  | .hear next, bounded => by
    simp only [Hearing.reading, Hearing.blocksAtMost]
    intro other
    split
    · exact Hearing.reading_blocksAtMost_zero read (next _) (bounded _)
    · trivial
  | .coin _ _, bounded => bounded

/-- A number of values heard draws no coin. -/
theorem hearList_blocksAtMost_zero :
    (count : Nat) → (hearList count : Hearing Message CoinType Coin (List Message)).blocksAtMost 0
  | 0 => trivial
  | count + 1 => fun _ =>
    Hearing.blocksAtMost_map _ _ (hearList_blocksAtMost_zero count)

/-- Lists of values heard in turn draw no coin. -/
theorem hearEach_blocksAtMost_zero :
    (counts : List Nat) →
      (hearEach counts : Hearing Message CoinType Coin (List (List Message))).blocksAtMost 0
  | [] => trivial
  | count :: counts =>
    Hearing.blocksAtMost_bind (later := 0)
      (fun _ => Hearing.blocksAtMost_map _ _ (hearEach_blocksAtMost_zero counts))
      (hearList count) (hearList_blocksAtMost_zero count)

end Opening

end

end Demonstrandum
