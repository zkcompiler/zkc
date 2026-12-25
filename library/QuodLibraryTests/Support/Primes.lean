module

public import QuodLibrary.Arithmetic.Spec.Residues
public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LucasLehmer

/-! The prime fields of the tests, each presented in the bytes that hold its residues: one of 255
bits in 32 bytes, and one of 31 bits in 4, whose modulus is proved a prime. -/

namespace QuodLibraryTests.Primes

open QuodLibrary.Arithmetic

@[expose] public section

/-- A prime of 255 bits. That it is one is not proved here. -/
def large : Nat := 2 ^ 255 - 19

/-- A prime of 31 bits. -/
def small : Nat := 2 ^ 31 - 1

instance : NeZero large := ⟨by decide +kernel⟩
instance : NeZero small := ⟨by decide +kernel⟩

/-- The number of 31 bits is a prime, by the test of Lucas and Lehmer. -/
theorem small_prime : Nat.Prime small :=
  lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)

instance : Fact (Nat.Prime small) := ⟨small_prime⟩

/-- The integers modulo the number of 255 bits, in 32 bytes. -/
def largeField : Presented (ZMod large) := residuesIn large 32 (by decide +kernel)

/-- The integers modulo the prime of 31 bits, in 4 bytes. -/
def smallField : Presented (ZMod small) := residuesIn small 4 (by decide +kernel)

end

end QuodLibraryTests.Primes
