module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Primality

/-!
# The primes of the fields that schemes run over

The arithmetic unit takes any modulus, and a statement over a field asks for a prime
(`QuodLibrary.Arithmetic.record`). So a number that a scheme is deployed at is proved a prime here,
once, by a certificate of Lucas: a primitive root of it with the prime factors of the number below
it, each of these with its own certificate. Mathlib searches for the certificate. In the steps that
the search takes it does not split a product of large primes, so of each such product it is given
every factor but one.
-/

namespace QuodLibrary.Arithmetic.Primes

@[expose] public section

/-- The prime of 255 bits by which Curve25519 is named: the curve is over the field of this size. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- A prime of 31 bits, the eighth of Mersenne. -/
def mersenne : Nat := 2 ^ 31 - 1

/-- A prime of 256 bits: 189 below the power of two. The order of a group of residues is one. -/
def below256 : Nat := 2 ^ 256 - 189

end

public section

theorem p25519_prime : Nat.Prime p25519 := by
  rw [p25519]
  primality (cert := .search { factors := [31757755568855353, 72106336199] })

theorem mersenne_prime : Nat.Prime mersenne := by
  rw [mersenne]
  primality

theorem below256_prime : Nat.Prime below256 := by
  rw [below256]
  primality (cert := .search { factors := [1219974856409, 23236691026952546459] })

instance : Fact (Nat.Prime p25519) := ⟨p25519_prime⟩
instance : Fact (Nat.Prime below256) := ⟨below256_prime⟩
instance : Fact (Nat.Prime mersenne) := ⟨mersenne_prime⟩

end

end QuodLibrary.Arithmetic.Primes
