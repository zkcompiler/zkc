module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.Primality

/-!
# The primes of the fields that schemes run over

The arithmetic unit takes any modulus, and a statement over a field asks for a prime
(`QuodLibrary.Arithmetic.record`). So a number that a scheme is deployed at is proved a prime here,
once: of 255 and of 256 bits by a certificate of Lucas, a primitive root of it with the prime
factors of the number below it, each of these with its own certificate; and of 31 bits by the test
of Lucas and Lehmer.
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
  primality (cert := .witnesses [
    .lucas ⟨2, [2, 3, 65147,
      74058212732561358302231226437062788676166966415465897661863160754340907]⟩,
    .lucas ⟨2, [2, 3, 353, 57467, 132049, 1923133, 31757755568855353,
      75445702479781427272750846543864801]⟩,
    .lucas ⟨7, [2, 3, 5, 75707, 72106336199, 1919519569386763]⟩,
    .lucas ⟨10, [2, 3, 31, 107, 223, 4153, 430751]⟩,
    .lucas ⟨2, [2, 3, 7, 19, 47, 127, 8574133]⟩,
    .lucas ⟨7, [2, 13, 2773320623]⟩, .lucas ⟨5, [2, 2437, 569003]⟩,
    .lucas ⟨2, [2, 3, 7, 103, 991]⟩, .lucas ⟨2, [2, 3, 43, 3727]⟩,
    .lucas ⟨2, [2, 7, 97, 419]⟩, .lucas ⟨17, [2, 5, 1723]⟩, .lucas ⟨26, [2, 3, 7, 131]⟩,
    .lucas ⟨2, [2, 37853]⟩, .lucas ⟨2, [2, 32573]⟩, .lucas ⟨2, [2, 59, 487]⟩,
    .lucas ⟨2, [2, 9463]⟩, .lucas ⟨2, [2, 17, 479]⟩, .lucas ⟨3, [2, 3, 19, 83]⟩,
    .lucas ⟨5, [2, 3, 173]⟩, .lucas ⟨3, [2, 3, 23]⟩, .lucas ⟨2, [2, 3, 7, 29]⟩,
    .lucas ⟨3, [2, 3, 7, 41]⟩])

theorem mersenne_prime : Nat.Prime mersenne :=
  lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)

theorem below256_prime : Nat.Prime below256 := by
  rw [below256]
  primality (cert := .witnesses [
    .lucas ⟨2, [2, 3, 29, 222587, 1521613, 4463413,
      440208639276132997491800604758226661590679912188273141493]⟩,
    .lucas ⟨2, [2, 3, 7, 13, 1219974856409, 23236691026952546459, 14220365526706201077871]⟩,
    .lucas ⟨6, [2, 3, 5, 23, 2221, 36151, 87881, 973591]⟩,
    .lucas ⟨2, [2, 7, 41, 587, 68964293214041]⟩, .lucas ⟨12, [2, 5, 7, 246301047193]⟩,
    .lucas ⟨5, [2, 3, 10262543633]⟩, .lucas ⟨6, [2, 7, 11, 3761, 526583]⟩,
    .lucas ⟨3, [2, 11, 83, 702529]⟩, .lucas ⟨2, [2, 3, 371951]⟩, .lucas ⟨23, [2, 3, 3659]⟩,
    .lucas ⟨2, [2, 7, 13, 1223]⟩, .lucas ⟨5, [2, 7, 29, 1297]⟩, .lucas ⟨13, [2, 5, 43, 173]⟩,
    .lucas ⟨13, [2, 3, 5, 17, 23, 83]⟩, .lucas ⟨2, [2, 3, 73, 193]⟩, .lucas ⟨5, [2, 13, 47]⟩,
    .lucas ⟨3, [2, 3, 5, 241]⟩, .lucas ⟨2, [2, 31, 59]⟩, .lucas ⟨2, [2, 3, 5, 37]⟩,
    .lucas ⟨3, [2, 5, 47]⟩, .lucas ⟨3, [2, 5, 13]⟩, .lucas ⟨10, [2, 3]⟩])

instance : Fact (Nat.Prime p25519) := ⟨p25519_prime⟩
instance : Fact (Nat.Prime below256) := ⟨below256_prime⟩
instance : Fact (Nat.Prime mersenne) := ⟨mersenne_prime⟩

end

end QuodLibrary.Arithmetic.Primes
