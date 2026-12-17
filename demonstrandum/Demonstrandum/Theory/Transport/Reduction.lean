module

public import Demonstrandum.Theory.Transport.Profile
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-!
# Decoders by reduction: the exact one and the wide one

The coins of a type are ranked: they are in bijection with the numbers below the size of the
type. The decoder by reduction reads a chunk, a number below a bound, at a type as the coin
ranked at the residue of the chunk modulo the size (`reduction`). It never misses.

A residue has at most one chunk more than the bound over the size (`residues_le`), and exactly
that quotient where the size divides the bound (`residues_le_of_dvd`). So the decoder is exact
where every supported size divides the bound: within the ratio one of a uniform coin, with no
miss (`Profile.exact`), as for a coin of a power of two read from bytes. And it is wide where
every supported size divides the bound or is at most the bound over two to a power: within the
ratio one plus two to the minus that power, with no miss (`Profile.wide`), as for an element of
a field of a prime read from a number of bytes some bits wider than the prime. A chunk of bytes
is a number below a power of 256 by `Profile.carry`.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

@[expose] public section

/-- The decoder by reduction: a chunk below the bound is read at a type as the coin ranked at
its residue modulo the size of the type. A type of size zero has no coin. -/
def reduction (bound : Nat) (size : CoinType → Nat) (rank : ∀ type, Fin (size type) ≃ Coin type) :
    (type : CoinType) → Fin bound → Option (Coin type) :=
  fun type chunk =>
    if positive : 0 < size type then
      some (rank type ⟨chunk.val % size type, Nat.mod_lt _ positive⟩)
    else none

end

public section

/-- The chunks below a bound of one residue modulo a size are at most one more than the bound
over the size: two chunks of one residue and one quotient are the same chunk. -/
theorem residues_le (bound size residue : Nat) :
    (Finset.univ.filter fun chunk : Fin bound => chunk.val % size = residue).card ≤
      bound / size + 1 := by
  rw [← Finset.card_range (bound / size + 1)]
  refine Finset.card_le_card_of_injOn (fun chunk => chunk.val / size) ?_ ?_
  · intro chunk _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right chunk.isLt.le))
  · intro chunk member other member' same
    have residues := (Finset.mem_filter.mp member).2.trans (Finset.mem_filter.mp member').2.symm
    change chunk.val / size = other.val / size at same
    exact Fin.ext (by rw [← Nat.mod_add_div chunk.val size, ← Nat.mod_add_div other.val size,
      residues, same])

/-- Where the size divides the bound, the chunks of one residue are at most the bound over the
size. -/
theorem residues_le_of_dvd (bound size residue : Nat) (divides : size ∣ bound) :
    (Finset.univ.filter fun chunk : Fin bound => chunk.val % size = residue).card ≤
      bound / size := by
  rw [← Finset.card_range (bound / size)]
  refine Finset.card_le_card_of_injOn (fun chunk => chunk.val / size) ?_ ?_
  · intro chunk _
    exact Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd divides chunk.isLt)
  · intro chunk member other member' same
    have residues := (Finset.mem_filter.mp member).2.trans (Finset.mem_filter.mp member').2.symm
    change chunk.val / size = other.val / size at same
    exact Fin.ext (by rw [← Nat.mod_add_div chunk.val size, ← Nat.mod_add_div other.val size,
      residues, same])

/-- A count over a bound against a ratio of two naturals times the chance of one of a size, as
naturals. -/
theorem count_le_ratio {count bound numerator denominator size : Nat} (nonzero : bound ≠ 0)
    (nonzero' : denominator ≠ 0) (positive : size ≠ 0)
    (le : count * (denominator * size) ≤ numerator * bound) :
    (count : ENNReal) / bound ≤ (numerator : ENNReal) / denominator * (size : ENNReal)⁻¹ := by
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top, nonzero])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top, nonzero', positive])]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast le

/-- A uniform chunk is decoded by reduction to a coin with the count of the chunks of its
rank's residue, out of the bound. -/
theorem reduction_chance (bound : Nat) [NeZero bound] (size : CoinType → Nat)
    (rank : ∀ type, Fin (size type) ≃ Coin type) (type : CoinType) (value : Coin type) :
    Pr{let chunk ← $ᵗ (Fin bound)}[reduction bound size rank type chunk = some value] =
      ((Finset.univ.filter fun chunk : Fin bound =>
        chunk.val % size type = ((rank type).symm value).val).card : ENNReal) / bound := by
  classical
  have positive : 0 < size type := Fin.pos ((rank type).symm value)
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  congr 3
  ext chunk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [reduction, positive, dite_true, Option.some.injEq]
  rw [← Equiv.eq_symm_apply, Fin.ext_iff]

variable [∀ type, SampleableType (Coin type)]

/-- A uniform coin of a ranked type is each coin with one over the size. -/
theorem ranked_chance (size : CoinType → Nat) (rank : ∀ type, Fin (size type) ≃ Coin type)
    (type : CoinType) (value : Coin type) :
    Pr{let drawn ← $ᵗ (Coin type)}[drawn = value] = (size type : ENNReal)⁻¹ := by
  let : Fintype (Coin type) := Fintype.ofEquiv _ (rank type)
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_congr (rank type).symm,
    Fintype.card_fin]

/-- The decoder by reduction never misses: every coin type that can be sampled has a coin, so
its size is not zero. -/
theorem reduction_miss (bound : Nat) [NeZero bound] (size : CoinType → Nat)
    (rank : ∀ type, Fin (size type) ≃ Coin type) (type : CoinType) :
    slotMiss (Fin bound) (reduction bound size rank) type = 0 := by
  have positive : 0 < size type :=
    Fin.pos ((rank type).symm (Classical.arbitrary (Coin type)))
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun chunk _ => ?_
  simp [reduction, positive]

/-- A ratio of two naturals is at least one where the numerator is at least the denominator. -/
theorem one_le_ratio {numerator denominator : Nat} (nonzero : denominator ≠ 0)
    (le : denominator ≤ numerator) : (1 : ENNReal) ≤ (numerator : ENNReal) / denominator := by
  rw [ENNReal.le_div_iff_mul_le (by simp [nonzero]) (by simp), one_mul]
  exact_mod_cast le

end

@[expose] public section

variable [∀ type, SampleableType (Coin type)]

/-- **The exact decoder.** Where every supported size divides the bound, the decoder by
reduction is within the ratio one of a uniform coin and never misses. -/
noncomputable def Profile.exact (bound : Nat) [NeZero bound] (size : CoinType → Nat)
    (rank : ∀ type, Fin (size type) ≃ Coin type) (supports : CoinType → Bool)
    (divides : ∀ type, supports type = true → size type ∣ bound) (capacity : Nat) :
    Profile CoinType Coin where
  Chunk := Fin bound
  capacity := capacity
  supports := supports
  decode := reduction bound size rank
  ratio := 1
  miss := 0
  one := le_rfl
  biased := fun type supported value => by
    have positive : 0 < size type := Fin.pos ((rank type).symm value)
    rw [reduction_chance, ranked_chance size rank, show (1 : ENNReal) = (1 : ℕ) / (1 : ℕ) by
      simp]
    refine count_le_ratio (NeZero.ne bound) one_ne_zero positive.ne' ?_
    have counted := residues_le_of_dvd bound (size type) ((rank type).symm value).val
      (divides type supported)
    calc _ ≤ bound / size type * (1 * size type) := Nat.mul_le_mul_right _ counted
      _ = 1 * bound := by rw [one_mul, one_mul, Nat.div_mul_cancel (divides type supported)]
  missed := fun type _ => (reduction_miss bound size rank type).le

/-- **The wide decoder.** Where every supported size divides the bound, or the bound is at least
the size times two to the power `extra`, the decoder by reduction is within the ratio
`(2 ^ extra + 1) / 2 ^ extra`, one plus two to the minus `extra`, of a uniform coin, and never
misses. At a size that divides the bound it is exact, and the ratio is slack there. -/
noncomputable def Profile.wide (bound : Nat) [NeZero bound] (size : CoinType → Nat)
    (rank : ∀ type, Fin (size type) ≃ Coin type) (supports : CoinType → Bool) (extra : Nat)
    (wide : ∀ type, supports type = true → size type ∣ bound ∨ size type * 2 ^ extra ≤ bound)
    (capacity : Nat) : Profile CoinType Coin where
  Chunk := Fin bound
  capacity := capacity
  supports := supports
  decode := reduction bound size rank
  ratio := ((2 ^ extra + 1 : ℕ) : ENNReal) / ((2 ^ extra : ℕ) : ENNReal)
  miss := 0
  one := one_le_ratio (by positivity) (Nat.le_succ _)
  biased := fun type supported value => by
    have positive : 0 < size type := Fin.pos ((rank type).symm value)
    rw [reduction_chance, ranked_chance size rank]
    refine count_le_ratio (NeZero.ne bound) (by positivity) positive.ne' ?_
    rcases wide type supported with divides | margin
    · have counted := residues_le_of_dvd bound (size type) ((rank type).symm value).val divides
      calc _ ≤ bound / size type * (2 ^ extra * size type) := Nat.mul_le_mul_right _ counted
        _ = 2 ^ extra * (bound / size type * size type) := by ring
        _ = 2 ^ extra * bound := by rw [Nat.div_mul_cancel divides]
        _ ≤ (2 ^ extra + 1) * bound := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have counted := residues_le bound (size type) ((rank type).symm value).val
      calc _ ≤ (bound / size type + 1) * (2 ^ extra * size type) :=
            Nat.mul_le_mul_right _ counted
        _ = bound / size type * size type * 2 ^ extra + size type * 2 ^ extra := by ring
        _ ≤ bound * 2 ^ extra + bound :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) margin
        _ = (2 ^ extra + 1) * bound := by ring
  missed := fun type _ => (reduction_miss bound size rank type).le

end

public section

variable [∀ type, SampleableType (Coin type)]

/-- The ratio of the wide decoder is one plus two to the minus `extra`. -/
theorem Profile.wide_ratio (bound : Nat) [NeZero bound] (size : CoinType → Nat)
    (rank : ∀ type, Fin (size type) ≃ Coin type) (supports : CoinType → Bool) (extra : Nat)
    (wide : ∀ type, supports type = true → size type ∣ bound ∨ size type * 2 ^ extra ≤ bound)
    (capacity : Nat) :
    (Profile.wide bound size rank supports extra wide capacity).ratio =
      1 + ((2 : ENNReal) ^ extra)⁻¹ := by
  change ((2 ^ extra + 1 : ℕ) : ENNReal) / ((2 ^ extra : ℕ) : ENNReal) = _
  rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.div_self (by simp) (by simp), one_div]

end

end Demonstrandum
