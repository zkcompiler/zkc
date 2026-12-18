module

import Demonstrandum.Bridge.World.Coins
import DemonstrandumTests.Support.Trits
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The uniform sampler of every coin type, at a vocabulary with one primitive coin type, a
trit, whose sampler the sampling holds: a Boolean, a bounded natural, the trit, a tuple and a
sequence whose items are of different types each give every value the chance of one over the
number of values. A type that is no coin type has no coin type of the vocabulary: a natural,
bytes, a natural below zero, a variant, a sequence with an item that is no coin type, and a
primitive type that the vocabulary does not declare a coin type. -/

namespace DemonstrandumTests.Bridge.World.Coins

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- The primitive coin type. -/
def trit : Key := key% "trit"

/-- A primitive type that is no coin type. -/
def plain : Key := key% "plain"

/-- A vocabulary with the trit as a coin type and a plain primitive type, in the order of
their keys. -/
def vocabulary : Vocabulary := ⟨[⟨trit, true⟩, ⟨plain, false⟩], [], [], []⟩

/-- Every primitive type is a trit, written as one byte. -/
def interpretation : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Fin 3
  inhabited := fun _ => ⟨0⟩
  functions := ()
  formats := DemonstrandumTests.trits
  readers := ReadersAligned.empty rfl

abbrev I := interpretation

/-- The sampling of the trit: the uniform sampler of three values. -/
def sampling : Sampling I := ⟨fun _ _ => (inferInstance : SampleableType (Fin 3))⟩

instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf I type) :=
  sampling.uniform type

def boolean : CoinTypeOf vocabulary := ⟨.bool, rfl⟩
def belowFive : CoinTypeOf vocabulary := ⟨.bounded 5, rfl⟩
def tritCoin : CoinTypeOf vocabulary := ⟨.primitive trit, by decide⟩
def pair : CoinTypeOf vocabulary := ⟨.tuple [.bool, .bounded 5], rfl⟩
def mixed : CoinTypeOf vocabulary := ⟨.sequence 3 ![.bool, .bounded 3, .primitive trit], by decide⟩

/-! ## Each value has its uniform chance -/

/-- A value of a coin type is drawn with one over the number of values of the type. -/
theorem chance (type : CoinTypeOf vocabulary) (value : CoinOf I type) :
    Pr{let coin ← $ᵗ (CoinOf I type)}[coin = value] = (Nat.card (CoinOf I type) : ENNReal)⁻¹ :=
  SampleableType.prEvent_uniformSample_eq_singleton_natCard value

example : Pr{let coin ← $ᵗ (CoinOf I boolean)}[coin = true] = 1 / 2 :=
  (chance boolean true).trans (by show ((Nat.card Bool : Nat) : ENNReal)⁻¹ = 1 / 2; simp)

example : Pr{let coin ← $ᵗ (CoinOf I belowFive)}[coin = (3 : Fin 5)] = 1 / 5 :=
  (chance belowFive (3 : Fin 5)).trans
    (by show ((Nat.card (Fin 5) : Nat) : ENNReal)⁻¹ = 1 / 5; simp)

-- The trit is drawn by the sampler that the sampling holds.
example : Pr{let coin ← $ᵗ (CoinOf I tritCoin)}[coin = (2 : Fin 3)] = 1 / 3 :=
  (chance tritCoin (2 : Fin 3)).trans
    (by show ((Nat.card (Fin 3) : Nat) : ENNReal)⁻¹ = 1 / 3; simp)

example : Pr{let coin ← $ᵗ (CoinOf I pair)}[coin = (true, (4 : Fin 5), ())] = 1 / 10 :=
  (chance pair (true, (4 : Fin 5), ())).trans
    (by show ((Nat.card (Bool × Fin 5 × Unit) : Nat) : ENNReal)⁻¹ = 1 / 10; simp)

-- A sequence of a Boolean, a natural below three and a trit: two times three times three
-- values.
example (value : CoinOf I mixed) :
    Pr{let coin ← $ᵗ (CoinOf I mixed)}[coin = value] = 1 / 18 := by
  refine (chance mixed value).trans ?_
  show ((Nat.card ((position : Fin 3) →
    El I.carrier (![.bool, .bounded 3, .primitive trit] position)) : Nat) : ENNReal)⁻¹ = 1 / 18
  rw [Nat.card_pi, Fin.prod_univ_three]
  show ((Nat.card Bool * Nat.card (Fin 3) * Nat.card (Fin 3) : Nat) : ENNReal)⁻¹ = 1 / 18
  simp

/-! ## A type that is no coin type -/

theorem not_coin {type : GroundTy} (refused : type.isCoin vocabulary.coinType = false)
    (coin : CoinTypeOf vocabulary) : coin.val ≠ type := fun same => by
  have := coin.property
  rw [same, refused] at this
  cases this

example (coin : CoinTypeOf vocabulary) : coin.val ≠ .nat := not_coin rfl coin
example (coin : CoinTypeOf vocabulary) : coin.val ≠ .bytes := not_coin rfl coin
example (coin : CoinTypeOf vocabulary) : coin.val ≠ .bounded 0 := not_coin rfl coin
example (coin : CoinTypeOf vocabulary) : coin.val ≠ .variant [.bool, .bool] := not_coin rfl coin
example (coin : CoinTypeOf vocabulary) : coin.val ≠ .sequence 2 ![.bool, .nat] :=
  not_coin (by decide) coin
example (coin : CoinTypeOf vocabulary) : coin.val ≠ .primitive plain := not_coin (by decide) coin

end DemonstrandumTests.Bridge.World.Coins
