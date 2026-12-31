module

import Demonstrandum.Statement.Published.Verdict
import QuodLibrary.Provers
import QuodSchemes.Record
import QuodSchemes.SumCheck.Datum

/-!
# Verdicts of sum-check, decided by the kernel

The generated verifier of sum-check runs here in the kernel, over the arithmetic of the prime field
and the line, on the bytes of a claim and of a proof (`Quod.Datum.Instance.verdict`). The instance
is that of a table with two columns and two rows.

The rows are `3, 5` and `7, 11`, so the sum is `3 * 5 + 7 * 11 = 92`. A proof is one message, the
polynomial of the one round by its three coefficients: that of the true claim is
`(3 + 4 * X) * (5 + 6 * X) = 15 + 38 * X + 24 * X ^ 2`.

- **The true claim is accepted with that polynomial** (`accepted`).
- **Refused at a check** (`rejected`): another sum; a polynomial whose values at zero and at one
  have another sum; and one whose values there have the sum of the claim, at the coin.
- **An element has one sequence of bytes.** The number that is the modulus more is the same element,
  and 32 bytes hold it. In a message the verifier rejects it (`rejected`), and in a claim the bytes
  are no claim, so there is no verdict.
-/

namespace QuodSchemesTests.SumCheck.Verdict

open Quod.Datum Demonstrandum QuodSchemes.SumCheck
open QuodLibrary (catalogue provers)
open QuodLibrary.Arithmetic (naturalBytes)

/-- The record makes an instance at two columns and one variable. -/
theorem made : (Table.scheme.made [2, 1] catalogue provers).isSome = true := by decide +kernel

/-- The instance. -/
abbrev whole : Quod.Datum.Instance := ((Table.scheme.made [2, 1] catalogue provers).get made).1

/-- The modulus of the field. -/
def modulus : Nat := 2 ^ 255 - 19

/-- Numbers, each in 32 bytes. -/
def written (numbers : List Nat) : List UInt8 := numbers.flatMap (naturalBytes 32)

/-- The bytes of a proof: its one message, after the count of the bytes. -/
def saying (coefficients : List Nat) : List UInt8 := 96 :: written coefficients

/-- **The verifier accepts the true claim and its proof.** -/
theorem accepted :
    whole.verdict catalogue (written [3, 5, 7, 11, 92]) (saying [15, 38, 24]) = some true := by
  decide +kernel

/-- **It rejects** another sum, a polynomial with another sum at zero and at one, another
polynomial with that sum, and the first with an element written as the number one modulus above. -/
theorem rejected :
    [([3, 5, 7, 11, 93], [15, 38, 24]), ([3, 5, 7, 11, 92], [15, 39, 24]),
        ([3, 5, 7, 11, 92], [14, 40, 24]), ([3, 5, 7, 11, 92], [15 + modulus, 38, 24])].map
      (fun (claim, message) => whole.verdict catalogue (written claim) (saying message)) =
    List.replicate 4 (some false) := by
  decide +kernel

/-- A claim with an element written so is no claim. -/
example : whole.verdict catalogue (written [3 + modulus, 5, 7, 11, 92]) (saying [15, 38, 24]) =
    none := by decide +kernel

-- So many bytes hold these numbers: it is their value that is refused, and not their length.
example : 15 + modulus < 256 ^ 32 := by decide +kernel

end QuodSchemesTests.SumCheck.Verdict
