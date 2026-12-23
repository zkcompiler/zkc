module

public import Demonstrandum.Theory.Opening.SideGames

/-!
# Splitting the provider's game over independent random functions

`Rules.independent` is a split (`Split`, in `Opening.Composition`) of the game of two rules over two
independent primitives (`Rules.separate`, over the sum of the primitives, at the tariff given by
side and the joined classes `twoClasses`) into the game of each rule over its own primitive. It
splits the game by side over the one primitive that is the sum (`Rules.shared`, in
`Opening.SharedSplit`, at the rules extended by `leftLog` and `rightLog`), and then translates each
side's player by the handler that keeps the cache of the other primitive private
(`LeftPrimitive.handler`, `RightPrimitive.handler`, in `Opening.PrivateHandlers`). The budgets are
kept by `LeftPrimitive.within` and `RightPrimitive.within`, and the advantages are equal by
`LeftPrimitive.advantage` and `RightPrimitive.advantage` (in `Opening.SideGames`). So each side's
player has its own primitive and simulates only the other, and the player of the whole may ask the
two primitives and declare roots in any order.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {L R : Type} {C Y I V E : L → Type} {D Z J W F : R → Type}
  (left : Rules prim C Y I V E) (right : Rules prim D Z J W F)

variable [DecidableEq L] [DecidableEq R] [∀ l, DecidableEq (C l)] [∀ r, DecidableEq (D r)]
  [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]

section Separate

variable {κ : Type} {other : OracleSpec.{0, 0} κ}
  (second : Rules other D Z J W F)
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]

/-- Each marginal player gets its own service and simulates only the other.
Queries and declarations in either order are allowed. -/
noncomputable def Rules.independent (f : L → Nat) (g : R → Nat)
    (count work : Nat) (a : List (Key × (ι → Bool))) (b : List (Key × (κ → Bool))) :
    Split ((left.separate second).game (Sum.elim f g) count work
      (prim + other).randomOracle ∅ (twoClasses a b))
      (left.game f count work prim.randomOracle ∅ a)
      (second.game g count work other.randomOracle ∅ b) := by
  let split := (left.extend (prim + other) leftLog).shared (second.extend (prim + other) rightLog)
    f g count work (twoClasses a b)
  exact {
    firstPlayer := fun player => translated (LeftPrimitive.handler C) ∅ (split.firstPlayer player)
    secondPlayer := fun player =>
      translated (RightPrimitive.handler D) ∅ (split.secondPlayer player)
    firstWithin := fun budget player held =>
      LeftPrimitive.within left f count work a b budget _ (split.firstWithin budget player held)
    secondWithin := fun budget player held =>
      RightPrimitive.within second g count work a b budget _ (split.secondWithin budget player held)
    le := fun player => (split.le player).trans_eq (congrArg₂ (· + ·)
      (LeftPrimitive.advantage left f count work a b (split.firstPlayer player))
      (RightPrimitive.advantage second g count work a b (split.secondPlayer player)))
  }

end Separate

end

end Demonstrandum.Opening
