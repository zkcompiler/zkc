module

public import Mathlib.Tactic.Primality.Lucas
public import QuodLibrary.Arithmetic.Primes
import Mathlib.FieldTheory.Finite.Basic

/-!
# Whether a number is a prime, at the size of a field

A command decides the premises of a theorem where it takes the theorem, and that the modulus of a
field is a prime can be one of them. Mathlib decides it by trying the numbers below, which does not
end at the size of a field. `decided` decides the same proposition, and at that size it ends at once
in two cases. A prime of the library stands in a list, with its proof (`known`). And a number at
which `2 ^ (n - 1)` is not one modulo `n` is no prime, by the theorem of Fermat (`not_prime`): few
numbers that are none pass this. Any other number goes to Mathlib's decision. So a large prime that
is to be a premise belongs in `QuodLibrary.Arithmetic.Primes` and in the list.
-/

namespace QuodLibrary.Arithmetic.Primes

open Mathlib.Tactic.Primality (powMod powMod_def)

public section

/-- The primes of the library. -/
@[expose] def known : List Nat := [p25519, below256, mersenne]

theorem known_prime : ∀ number ∈ known, Nat.Prime number := by
  simp [known, p25519_prime, below256_prime, mersenne_prime]

/-- **A number above two is no prime where two to the number before it is not one modulo it.** -/
theorem not_prime {number : Nat} (above : 2 < number)
    (power : powMod 2 (number - 1) number ≠ 1) : ¬ Nat.Prime number := by
  intro prime
  have : Fact (Nat.Prime number) := ⟨prime⟩
  have unit : ((2 : Nat) : ZMod number) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun divides => absurd (Nat.le_of_dvd (by omega) divides) (by omega)
  exact power <| by
    rw [powMod_def, ← ZMod.val_natCast, Nat.cast_pow, ZMod.pow_card_sub_one_eq_one unit,
      ZMod.val_one'' (by omega)]

/-- **Whether a number is a prime**: by the list of the library, by the theorem of Fermat, and else
by Mathlib's decision. -/
@[expose] def decided (number : Nat) : Decidable (Nat.Prime number) :=
  if listed : number ∈ known then .isTrue (known_prime number listed)
  else if fails : 2 < number ∧ powMod 2 (number - 1) number ≠ 1 then
    .isFalse (not_prime fails.1 fails.2)
  else Nat.decidablePrime number

end

end QuodLibrary.Arithmetic.Primes
