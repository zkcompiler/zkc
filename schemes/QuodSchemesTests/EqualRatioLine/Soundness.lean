module

import QuodSchemes.EqualRatioLine.Soundness
import QuodSchemesTests.EqualRatioLine.Runs

/-! The soundness of equal ratio over the line, used and controlled.

The use is the statement of the goal over the integers modulo `2 ^ 31 - 1` at a slot of 8 bytes.

The controls are of the record's predicate at the claim `(1, 1, 0, 1)`, which has no witness. It
does not hold before anything is heard. After the commitment `(2, 1)` it holds at the coin one,
where the response two is accepted, so the event that the bound counts is not empty and the error
of a block is not zero. It does not hold at the coin zero, where no response is accepted: a
response would be two by the first base and one by the second. -/

namespace QuodSchemesTests.EqualRatioLine.Soundness

open Demonstrandum Quod.Datum OracleComp QuodLibrary.Transport QuodSchemes.EqualRatioLine
open QuodLibrary.Arithmetic (Presented carrier)
open QuodLibraryTests.Primes (small smallField)

/-! ## The goal -/

example :
    statement 8 narrow.checked (ZMod small) smallField (request 8) ⟨0, Nat.zero_lt_two⟩ :=
  sound_holds (ZMod small) smallField narrow (by decide +kernel)

/-! ## The controls -/

/-- The interpretation of the runs. -/
abbrev I : Interpretation (vocabulary 8) := interpretation 8 narrow.checked (ZMod small) smallField

/-- The record's predicate at the claim `(1, 1, 0, 1)`. -/
abbrev holds (path : Path (Val (carrier (ZMod small))) (CoinTypeOf (vocabulary 8)) (CoinOf I)) :
    Prop :=
  relatedOrPasses narrow.checked (ZMod small) smallField (claimAt 1 1 0 1) path ()

/-- The claim has no witness: a witness would be zero by the first base and one by the second. -/
theorem unrelated : ¬ ∃ x : ZMod small, relates I SameRatio.linked []
    [encode (carrier (ZMod small)) claimG (claimAt 1 1 0 1), ofField x] := by
  rintro ⟨x, related⟩
  obtain ⟨first, second⟩ :=
    (relates_iff narrow.checked (ZMod small) smallField 1 1 0 1 x).mp related
  have apart : (0 : ZMod small) = 1 := by linear_combination first - second
  exact absurd apart (by decide +kernel)

-- Before anything is heard the predicate does not hold.
example : ¬ holds [] := by
  rintro (related | ⟨_, _, _, _, _, _, _, _, empty⟩)
  · exact unrelated related
  · cases empty

-- After the commitment `(2, 1)` it holds at the coin one, by the response two.
example : holds [.heard (ofCommit 2 1), .coin fieldCoin (1 : ZMod small)] :=
  .inr ⟨ofCommit 2 1, 2, 1, 1, 2, [], rfl,
    (accepted_iff narrow.checked (ZMod small) smallField 1 1 0 1 2 1 1 2).mpr
      ⟨by decide +kernel, by decide +kernel⟩, rfl⟩

-- And not at the coin zero: no response is two and one.
example : ¬ holds [.heard (ofCommit 2 1), .coin fieldCoin (0 : ZMod small)] := by
  rintro (related | ⟨first, a, b, coin, response, rest, reads, passes, same⟩)
  · exact unrelated related
  · obtain ⟨front, tail⟩ := List.cons.inj same
    obtain ⟨said, -⟩ := List.cons.inj tail
    obtain rfl : (0 : ZMod small) = coin := eq_of_heq (Path.Step.coin.inj said).2
    obtain rfl : ofCommit 2 1 = first := Path.Step.heard.inj front
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      ((readCommit_ofCommit (2 : ZMod small) 1).symm.trans reads))
    obtain ⟨byFirst, bySecond⟩ :=
      (accepted_iff narrow.checked (ZMod small) smallField 1 1 0 1 2 1 0 response).mp passes
    have apart : (2 : ZMod small) = 1 := by linear_combination bySecond - byFirst
    exact absurd apart (by decide +kernel)

end QuodSchemesTests.EqualRatioLine.Soundness
