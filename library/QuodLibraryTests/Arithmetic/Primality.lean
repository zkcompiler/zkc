module

meta import QuodLibrary.Arithmetic.Primality
import QuodLibrary.Arithmetic.Primality

/-!
# The decision whether a number is a prime

The kernel decides it at the primes of the library, at numbers of their size that are none, and at
small numbers. The commands ask the evaluator, which is asked here too.
-/

namespace QuodLibraryTests.Arithmetic.Primality

open QuodLibrary.Arithmetic.Primes

/-- What the decision tells of a number. -/
def told (number : Nat) : Bool := (decided number).decide

example : known.map told = [true, true, true] := by decide +kernel

example : [p25519 + 2, p25519 * p25519, p25519 * mersenne, 2 ^ 4095 + 1].map told =
    [false, false, false, false] := by decide +kernel

example : (List.range 14).filter told = [2, 3, 5, 7, 11, 13] := by decide +kernel

/-- 341 is 11 times 31, and passes the test of Fermat to the base 2. Mathlib's decision finds it. -/
example : Mathlib.Tactic.Primality.powMod 2 340 341 = 1 ∧ told 341 = false := by decide +kernel

#guard (known ++ [p25519 + 2, 341, 1000000007]).map (decided · |>.decide) =
  [true, true, true, false, false, true]

end QuodLibraryTests.Arithmetic.Primality
