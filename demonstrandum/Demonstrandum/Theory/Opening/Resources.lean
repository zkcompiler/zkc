module

public import Demonstrandum.Theory.Opening.Reading
public import Demonstrandum.Theory.Transport.Slots
import Demonstrandum.Theory.Compose.Seq

/-!
# The resources of the compiled hearing

Positioning a hearing at names at handles (`Hearing.positioned`, of `Demonstrandum.Theory.Oracle`)
keeps its bound on blocks, from outside a block and from inside one (`blocks_positioned`), and
positioning followed by a continuation with no block keeps what a profile of coins permits: no block
wider than the width, and every coin of a type allowed (`slots_positioned`). The driven decision
that ends the compiled hearing (`openingHearing`, of `Core`) has no block (`openingHearing_free`)
and does not stand at a coin (`openingHearing_hears_first`).

The compiled hearing hears one plain value more for each query: where the interaction at names
hears at most a number of values and is bounded at a count (`Bounded`, of `Core`), the compiled
hearing hears at most their sum (`compiled_count`). With that, the compiled hearing has at most
the blocks of the hearing at names and permits what the profile permits of it
(`Rules.resources`).

A hearing that draws no coin permits every type of coin, at every width
(`Hearing.permitsWithin_of_blocksAtMost_zero`).

SKELETON: real.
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

namespace Demonstrandum.Opening

open OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


section Positioned

variable {Later : Type}

/-- A hearing at names positioned at handles keeps its bound on blocks, from outside a block and
from inside one. -/
theorem blocks_positioned (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (table : Handles Label Com) {n : Nat} :
    (hearing.blocksAtMost n → (hearing.positioned table).blocksAtMost n) ∧
    (hearing.blocksInside n → (hearing.positioned table).blocksInside n) := by
  induction hearing generalizing n table with
  | done _ => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | reject => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | hear next ih =>
    constructor <;> intro holds message <;>
      exact (ih (message.named table.length) _).1 (holds _)
  | coin type next ih =>
    constructor
    · cases n with
      | zero => exact fun h => h.elim
      | succ n => exact fun h v => (ih v _).2 (h v)
    · exact fun h v => (ih v _).2 (h v)

/-- A hearing at names positioned at handles and followed by a continuation with no block
permits what a profile of coins permits of the hearing at names. -/
theorem slots_positioned {ok : CoinType → Prop} {width : Nat}
    {after : View × Handles Label Com → Hearing (Heard Plain Label Com) CoinType Coin Later}
    (free : ∀ t, (after t).blocksAtMost 0)
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (table : Handles Label Com) {remaining : Nat}
    (fits : hearing.permitsWithin ok width remaining) :
    ((hearing.positioned table).bind after).permitsWithin ok width remaining := by
  induction hearing generalizing table remaining with
  | done view => exact Hearing.permitsWithin_of_blocksAtMost_zero _ (free _)
  | reject => trivial
  | hear next ih => exact fun message => ih (message.named table.length) _ (fits _)
  | coin type next ih =>
    cases remaining with
    | zero => exact fits.elim
    | succ remaining => exact ⟨fits.1, fun v => ih v _ (fits.2 v)⟩

end Positioned

variable [DecidableEq Label] (P : Rules prim Com Payload Position Reply Evidence)
  (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

/-- The driven decision that ends the compiled hearing has no block. -/
theorem openingHearing_free (claim : Claim) (initial : View × Handles Label Com) :
    (openingHearing format names claim initial).blocksAtMost 0 :=
  Hearing.blocksAtMost_map _ _ (driveDecision_no_coins _ _)

/-- The driven decision that ends the compiled hearing does not stand at a coin. -/
theorem openingHearing_hears_first (claim : Claim) (initial : View × Handles Label Com) :
    (openingHearing format names claim initial).atCoin = false := by
  have h := openingHearing_free format names claim initial
  cases eq : openingHearing format names claim initial <;>
    simp_all [Hearing.atCoin, Hearing.blocksAtMost]

/-- Where the interaction at names hears at most `messages` values and is bounded at `count`,
the compiled hearing hears at most `messages + count` values. -/
theorem compiled_count {messages count work : Nat} (tariff : Label → Nat) (claim : Claim)
    (heard : (names.hearing claim).heardAtMost messages)
    (bounded : Bounded names tariff count work) :
    ((P.compile format names).hearing claim).heardAtMost (messages + count) := by
  refine Hearing.heardAtMost_positioned_bind (openingHearing format names claim) count
    (names.hearing claim) [] messages heard ?_
  intro view handles _
  exact Hearing.heardAtMost_map _ _ _ (driveDecision_heard format tariff _ (position_fits handles _
    Option.join tariff (bounded claim view)).2)

/-- One more plain value for each query and no further block or slot. -/
theorem Rules.resources (messages blocks width count work : Nat) (tariff : Label → Nat)
    (ok : CoinType → Prop) (claim : Claim)
    (heard : (names.hearing claim).heardAtMost messages)
    (coins : (names.hearing claim).blocksAtMost blocks)
    (slots : (names.hearing claim).permitsWithin ok width width)
    (bounded : Bounded names tariff count work) :
    ((P.compile format names).hearing claim).heardAtMost (messages + count) ∧
    ((P.compile format names).hearing claim).blocksAtMost blocks ∧
    ((P.compile format names).hearing claim).permitsWithin ok width width := by
  have free := openingHearing_free (Com := Com) format names claim
  refine ⟨compiled_count P format names tariff claim heard bounded, ?_,
    slots_positioned free _ _ slots⟩
  simpa only [Nat.zero_add, Rules.compile, NamedInteraction.over] using
    Hearing.blocksAtMost_bind free _
    ((blocks_positioned (names.hearing claim) ([] : Handles Label Com)).1 coins)

end

end Demonstrandum.Opening
