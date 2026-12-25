module

import QuodSchemesTests.EqualRatioLine.Runs
import QuodTests.Support.KernelRfl

/-! Both programs of equal ratio over the line, run over the integers modulo `2 ^ 255 - 19`, each in
32 bytes, at a slot of 64 bytes.

The programs run over a field, and that the modulus is a prime is a premise of each run, which is
not proved here. No operation of the programs reads it, so the kernel computes the run with the
premise open. The claim is `(3, 5, 21, 35)`, the witness is 7, and the nonce is above half of the
modulus. -/

namespace QuodSchemesTests.EqualRatioLine.Wide

open QuodLibraryTests.Primes (large largeField)

/-- The numbers of the field. -/
def field : Residues := ⟨large, 32⟩

/-- The bytes of the claim. -/
def claimed : List UInt8 := field.claim 21 35

/-- The nonce of the runs. -/
def nonce : Nat := 2 ^ 254 + 1000

/-- The line of the honest run, at the tag 9. -/
def line : List UInt8 := field.line [9] claimed nonce

/-- The honest proof, computed beside the programs. -/
def proof : List UInt8 := field.proof (width := 64) mixed [9] claimed 7 nonce

/-- Its response. -/
def response : Nat := field.response (width := 64) mixed line 7 nonce

-- The proof is the two chunks, of 64 bytes and of 32, each after its length.
example : proof = framed (field.commitment nonce) (field.element response) ∧
    proof.length = 1 + 64 + 1 + 32 := by
  decide +kernel

/-- The claim, which holds at the witness 7. -/
def claim : Claim (ZMod large) := (3, 5, 21, 35)

variable (prime : Nat.Prime large)

/-- The bytes that the prover's program gives, and the lines it asks. -/
def prove :=
  haveI : Fact (Nat.Prime large) := ⟨prime⟩
  EqualRatioLine.prove wide largeField

/-- What the verifier's program says to bytes, and the lines it asks. -/
def verify :=
  haveI : Fact (Nat.Prime large) := ⟨prime⟩
  EqualRatioLine.verify wide largeField

/-- The prover asks one line and says the proof that is computed beside it. -/
theorem proves : prove prime mixed nonce [9] claim 7 = (some proof, [line]) :=
  of_decide_eq_true (by kernel_rfl)

/-- The verifier asks the same line at that proof, and accepts. -/
theorem accepts : verify prime mixed [9] claim proof = (some true, [line]) :=
  of_decide_eq_true (by kernel_rfl)

/-- The next response is refused at the check. -/
theorem refuses_response : verify prime mixed [9] claim
    (framed (field.commitment nonce) (field.element ((response + 1) % large))) =
      (some false, [line]) :=
  of_decide_eq_true (by kernel_rfl)

/-- The proof is refused at the false claim `(3, 5, 21, 36)`. -/
theorem refuses_claim : verify prime mixed [9] (3, 5, 21, 36) proof =
    (some false, [field.line [9] (field.claim 21 36) nonce]) :=
  of_decide_eq_true (by kernel_rfl)

/-- The response written as the natural one modulus above is refused when it is read. -/
theorem refuses_residue : verify prime mixed [9] claim
    (framed (field.commitment nonce) (field.element (response + large))) =
      (some false, [line]) :=
  of_decide_eq_true (by kernel_rfl)

-- That natural is written in 32 bytes, so the read refuses its value and not its length.
example : response + large < 256 ^ 32 := by decide +kernel

/-- A proof with its last byte left out is refused before the coin. -/
theorem refuses_short : verify prime mixed [9] claim proof.dropLast = (some false, []) :=
  of_decide_eq_true (by kernel_rfl)

end QuodSchemesTests.EqualRatioLine.Wide
