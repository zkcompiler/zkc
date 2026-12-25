module

import QuodSchemesTests.EqualRatioLine.Runs

/-! Both programs of equal ratio over the line, run over the integers modulo `2 ^ 31 - 1`, each in
four bytes, at a slot of 8 bytes.

The claim is `(3, 5, 21, 35)`, the witness is 7, and the nonce is above half of the modulus, so the
products of the commitment are reduced. The honest proof is accepted, at two hashes. Beside it stand
the proofs that are refused: another response, another commitment, another witness, another tag,
another hash, another width of the slot, a false claim, an element written as a natural at or above
the modulus, and bytes left out or added. The verifier accepts a false claim at the coin zero, which
is why the error of soundness is not zero. -/

namespace QuodSchemesTests.EqualRatioLine.Narrow

open QuodLibraryTests.Primes (small smallField)

/-- The bytes that the prover's program gives, and the lines it asks. -/
def prove := EqualRatioLine.prove narrow smallField

/-- What the verifier's program says to bytes, and the lines it asks. -/
def verify := EqualRatioLine.verify narrow smallField

/-- The numbers of the field. -/
def field : Residues := ⟨small, 4⟩

/-! ## The honest run -/

/-- The claim, which holds at the witness 7. -/
def claim : Claim (ZMod small) := (3, 5, 21, 35)

/-- Its bytes. -/
def claimed : List UInt8 := field.claim 21 35

/-- The nonce of the runs. -/
def nonce : Nat := 2 ^ 30 + 1000

/-- The line of the honest run, at the tag 9. -/
def line : List UInt8 := field.line [9] claimed nonce

/-- The honest proof, computed beside the programs. -/
def proof : List UInt8 := field.proof (width := 8) mixed [9] claimed 7 nonce

/-- Its response. -/
def response : Nat := field.response (width := 8) mixed line 7 nonce

-- The prover asks one line and says the proof that is computed beside it. The verifier asks the
-- same line at the bytes that the prover's program gives, and accepts.
example : prove mixed nonce [9] claim 7 = (some proof, [line]) := by decide +kernel
example : (prove mixed nonce [9] claim 7).1.map (verify mixed [9] claim) =
    some (some true, [line]) := by
  decide +kernel
-- The slot whose every byte is 255 is a natural above the modulus, and the coin is its residue: the
-- two programs agree on it.
example : field.coin (width := 8) full line = (2 ^ 64 - 1) % small ∧ small < 2 ^ 64 - 1 := by
  decide +kernel
example : prove full nonce [9] claim 7 =
    (some (field.proof (width := 8) full [9] claimed 7 nonce), [line]) := by
  decide +kernel
example : verify full [9] claim (field.proof (width := 8) full [9] claimed 7 nonce) =
    (some true, [line]) := by
  decide +kernel

/-! ## Refused at the check

Each of these proofs is read to its end: the coin is drawn, and an equation of the check fails. -/

example : proof = framed (field.commitment nonce) (field.element response) := by decide +kernel
-- The next response.
example : verify mixed [9] claim
    (framed (field.commitment nonce) (field.element ((response + 1) % small))) =
      (some false, [line]) := by
  decide +kernel
-- The commitment to the next nonce, which is in the line.
example : verify mixed [9] claim
    (framed (field.commitment (nonce + 1)) (field.element response)) =
      (some false, [field.line [9] claimed (nonce + 1)]) := by
  decide +kernel
-- The proof with the witness 8.
example : verify mixed [9] claim (field.proof (width := 8) mixed [9] claimed 8 nonce) =
    (some false, [line]) := by
  decide +kernel
-- The honest proof at another tag, which is in the line, and at another hash.
example : verify mixed [8] claim proof = (some false, [field.line [8] claimed nonce]) := by
  decide +kernel
example : verify full [9] claim proof = (some false, [line]) := by decide +kernel
-- The honest proof at a slot of 64 bytes: the line is the same, and the coin is another.
example : EqualRatioLine.verify wide smallField mixed [9] claim proof = (some false, [line]) ∧
    EqualRatioLine.verify wide smallField mixed [9] claim
      (field.proof (width := 64) mixed [9] claimed 7 nonce) = (some true, [line]) := by
  decide +kernel

/-! ## A false claim -/

/-- A claim that holds at no witness: 21 is `7 * 3`, and 36 is not `7 * 5`. -/
def wrong : Claim (ZMod small) := (3, 5, 21, 36)

/-- The line of a proof of it at the nonce of the runs. -/
def wrongLine : List UInt8 := field.line [9] (field.claim 21 36) nonce

-- Neither the proof of the true claim nor that of the false one with the witness 7 is accepted.
example : verify mixed [9] wrong proof = (some false, [wrongLine]) := by decide +kernel
example : verify mixed [9] wrong (field.proof (width := 8) mixed [9] (field.claim 21 36) 7 nonce) =
    (some false, [wrongLine]) := by
  decide +kernel
-- **The error of soundness is not zero**: at the coin zero neither equation reads the ratios, and
-- the verifier accepts what the prover's program gives at the false claim.
example : (prove zero nonce [9] wrong 7).1.map (verify zero [9] wrong) =
    some (some true, [wrongLine]) := by
  decide +kernel

/-! ## Refused when read

An element has one sequence of bytes, and a proof is its two chunks. -/

-- The response written as the natural one modulus above: four bytes hold it, it is the same
-- element, and the read refuses it.
example : response + small < 256 ^ 4 ∧
    ((response + small : Nat) : ZMod small) = (response : ZMod small) := by
  decide +kernel
example : verify mixed [9] claim
    (framed (field.commitment nonce) (field.element (response + small))) =
      (some false, [line]) := by
  decide +kernel
-- The same for an element of the commitment, which is heard before the coin: nothing is asked.
example : verify mixed [9] claim
    (framed (field.element (3 * nonce % small + small) ++ field.element (5 * nonce % small))
      (field.element response)) = (some false, []) := by
  decide +kernel
-- A byte left out, a length with no bytes after it, and no proof at all: nothing is asked.
example : verify mixed [9] claim proof.dropLast = (some false, []) := by decide +kernel
example : verify mixed [9] claim (proof ++ [1]) = (some false, []) := by decide +kernel
example : verify mixed [9] claim [] = (some false, []) := by decide +kernel
-- An empty chunk after the response, and a response with a byte after the element in its chunk.
example : verify mixed [9] claim (proof ++ [0]) = (some false, [line]) := by decide +kernel
example : verify mixed [9] claim
    (framed (field.commitment nonce) (field.element response ++ [0])) =
      (some false, [line]) := by
  decide +kernel

end QuodSchemesTests.EqualRatioLine.Narrow
