module

public import QuodLibrary.Arithmetic.Primes
public import QuodLibrary.Arithmetic.Spec.Residues
public import Mathlib.Algebra.Field.ZMod

/-! The prime fields of the tests, each presented in the bytes that hold its residues: the integers
modulo the library's prime of 255 bits in 32 bytes, and modulo its prime of 31 bits in 4. -/

namespace QuodLibraryTests.Primes

open QuodLibrary.Arithmetic

@[expose] public section

/-- The prime of 255 bits. -/
abbrev large : Nat := Primes.p25519

/-- The prime of 31 bits. -/
abbrev small : Nat := Primes.mersenne

instance : NeZero large := ⟨by decide +kernel⟩
instance : NeZero small := ⟨by decide +kernel⟩

/-- The integers modulo the prime of 255 bits, in 32 bytes. -/
def largeField : Presented (ZMod large) := residuesIn large 32 (by decide +kernel)

/-- The integers modulo the prime of 31 bits, in 4 bytes. -/
def smallField : Presented (ZMod small) := residuesIn small 4 (by decide +kernel)

end

end QuodLibraryTests.Primes
