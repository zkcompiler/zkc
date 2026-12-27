module

import QuodLibrary.Arithmetic.Primes
import QuodLibrary.PrimeGroup.Format
import QuodLibrary.PrimeGroup.Module

/-!
# The elements of the group

At the modulus 23 and the order 11 the group is the eleven squares, and 2 is of that order. The
tests are of the power, the group with its scalars, and the format, each with a control. One is at a
prime of 255 bits and an order of 236 bits.
-/

namespace QuodLibraryTests.PrimeGroup.Element

open Demonstrandum QuodLibrary.PrimeGroup
open QuodLibrary.Arithmetic (naturalBytes)

/-! ## The power -/

example : power 23 2 11 = 1 ∧ power 23 5 11 = 22 ∧ power 23 5 22 = 1 := by decide +kernel
-- The power by zero is one, that of zero too, and modulo one it is zero.
example : power 23 5 0 = 1 ∧ power 23 0 0 = 1 ∧ power 23 0 3 = 0 ∧ power 1 5 0 = 0 := by
  decide +kernel
-- An exponent of 256 bits, whose power is known by its residue modulo 22.
example : power 23 5 (2 ^ 255) = 5 ^ (2 ^ 255 % 22) % 23 := by decide +kernel

/-- The law read at one exponent. -/
example : power 23 5 7 = 5 ^ 7 % 23 := power_eq 23 5 7

/-- A power by squaring that does not multiply once more where the exponent is odd. -/
def squaring (modulus base : Nat) : (bits exponent : Nat) → Nat
  | 0, _ => 1 % modulus
  | bits + 1, exponent =>
    let half := squaring modulus base bits (exponent / 2)
    half * half % modulus

/-- That is not the power. -/
example : ¬ ∀ modulus base exponent,
    squaring modulus base (exponent.log2 + 1) exponent = base ^ exponent % modulus :=
  fun law => absurd (law 23 2 1) (by decide +kernel)

/-! ## The elements -/

/-- The residues whose power by an order is one. -/
def residues (modulus order : Nat) : List Nat :=
  (List.range modulus).filter fun residue => power modulus residue order = 1 % modulus

-- The squares modulo 23, which are eleven. The negative of a square is none.
example : residues 23 11 = [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] := by decide +kernel
-- The order does not say how many there are: it is that number where it divides the modulus less
-- one and the modulus is a prime, and neither is asked.
example : residues 23 3 = [1] ∧ residues 8 2 = [1, 3, 5, 7] := by decide +kernel

/-- The element of a square. -/
def square (residue : Nat)
    (inside : residue < 23 ∧ residue ^ 11 % 23 = 1 % 23 := by decide) : Element 23 11 :=
  ⟨residue, inside.1, inside.2⟩

/-- Five is the residue of no element: its order is 22. -/
example : ¬ ∃ x : Element 23 11, x.residue = 5 := fun ⟨x, five⟩ =>
  absurd (five ▸ x.member) (by decide)

/-! ## The group with its scalars -/

-- The sum is the product of the residues, and a multiple is a power: `2 * 3 = 6`, `9 * 18 = 1` and
-- `2 ^ 5 = 9`.
example : square 2 + square 3 = square 6 ∧ square 9 + square 18 = 0 ∧
    (5 : ZMod 11) • square 2 = square 9 ∧ -square 2 = square 12 := by decide +kernel

/-- The laws of a group and of its scalars are those of the general theory. -/
example (x y : ZMod 11) (g h : Element 23 11) :
    (x + y) • g + x • h = x • (g + h) + y • g := by
  rw [add_smul, smul_add]
  abel

/-- A verifier that asks `z * g = a + c * u` accepts what a prover makes of a random scalar. -/
example (r c x : ZMod 11) (g : Element 23 11) : (r + c * x) • g = r • g + c • x • g := by
  rw [add_smul, mul_smul]

/-- **A multiple goes by the scalar modulo the order because the residue is an element**: at 5,
which is none, the power by 12 is not the power by one. -/
example : power 23 5 12 ≠ power 23 5 (12 % 11) := by decide +kernel

/-- With an order of zero every residue would be an element, and zero has no negative. -/
example : ¬ ∃ y : Element 23 0, (⟨0, by decide, by decide⟩ : Element 23 0) + y = 0 := by
  rintro ⟨y, sum⟩
  have residue := congrArg Element.residue sum
  rw [Element.residue_add, Element.residue_zero, Nat.zero_mul] at residue
  exact absurd residue (by decide)

/-! ## The format -/

/-- The residue that is read, and the bytes after it. -/
def reads (modulus order width : Nat) (bytes : List UInt8) : Option (Nat × List UInt8) :=
  (Element.read (modulus := modulus) (order := order) width bytes).map fun (x, rest) =>
    (x.residue, rest)

-- The low byte is first, and the bytes after an element are left. 258 is a square modulo 263.
example : (square 2).write 1 = [2] ∧ (square 2).write 2 = [2, 0] := by decide +kernel
example : reads 263 131 2 [2, 1, 7] = some (258, [7]) := by decide +kernel
-- Refused are the bytes of a residue that is no element, among them the negatives of the elements 2
-- and 1, those of zero, the modulus and what is above it, and bytes that are too few.
example : [[5], [21], [22], [0], [23], [25], []].map (reads 23 11 1) =
    List.replicate 7 none := by decide +kernel
example : reads 263 131 2 [2] = none := by decide +kernel

/-- The two laws, read at one element and at one sequence of bytes. -/
example : Element.read 1 ((square 2).write 1 ++ [7]) = some (square 2, [7]) :=
  Element.read_write (by decide) _ _

example : [2, 7] = (square 2).write 1 ++ [7] :=
  Element.write_of_read (by decide +kernel : Element.read 1 [2, 7] = some (square 2, [7]))

/-- **The bytes have to hold every residue**: 256 is an element modulo 257 at the order two, and in
one byte it is written as zero, which reads as nothing. -/
example : ¬ ∀ (x : Element 257 2) rest, Element.read 1 (x.write 1 ++ rest) = some (x, rest) :=
  fun law => absurd (law ⟨256, by decide, by decide⟩ []) (by decide +kernel)

/-- A read that takes a natural modulo 23 in place of refusing it. -/
def reducing (bytes : List UInt8) : Option (Element 23 11 × List UInt8) :=
  Element.read 1 (naturalBytes 1 (bytesNatural (bytes.take 1) % 23) ++ bytes.drop 1)

/-- With it an element has two sequences of bytes. -/
example : ¬ ∀ bytes x rest, reducing bytes = some (x, rest) → bytes = x.write 1 ++ rest :=
  fun law => absurd (law [25] (square 2) [] (by decide +kernel)) (by decide +kernel)

/-! ## At a prime of 255 bits -/

/-- A prime of 236 bits that divides the prime of 255 bits less one. -/
def order : Nat := 74058212732561358302231226437062788676166966415465897661863160754340907

example : (QuodLibrary.Arithmetic.Primes.p25519 - 1) % order = 0 := by decide +kernel

/-- The power of two by the cofactor, whose power by the order is one. -/
def generator : Nat := power QuodLibrary.Arithmetic.Primes.p25519 2 781764

-- It reads from its 32 bytes. Its negative does not, and neither does two.
example :
    let bytes (natural : Nat) := naturalBytes 32 natural
    let read (natural : Nat) :=
      (reads QuodLibrary.Arithmetic.Primes.p25519 order 32 (bytes natural)).isSome
    read generator = true ∧ read (QuodLibrary.Arithmetic.Primes.p25519 - generator) = false ∧
      read 2 = false := by decide +kernel

end QuodLibraryTests.PrimeGroup.Element
