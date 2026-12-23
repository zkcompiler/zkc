module

import QuodSchemesTests.RepeatedRound.Programs
import Quod.Codec.Digest

/-!
# The digests of the repeated round

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). `scripts/check_digests.py` computes both again, outside
Lean, from the sequences of bytes in `digest-items.txt`.
-/

namespace QuodSchemesTests.RepeatedRound.Digest

open Quod.Datum QuodSchemesTests.RepeatedRound.Programs
open QuodLibrary.Transport QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Generated

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0xc245418de9b4520d0c2b0be05f766323ff9c00ce2e8aaec816f3823461003001 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x653a2226472c8abc6a0e34c17f4e200f5b0bba1d24bcb2ec8b1c6b7b4f02a859 := by
  decide +kernel

/-- The verifier at another purpose, whose one byte is the only byte of the code that differs. -/
def otherPurpose : Resolved :=
  lineEntry [3] 0 1 1 hearer decision 2
    [repeated.signature.claim, repeated.signature.transcript, repeated.signature.output] []

-- One byte of code changed gives another digest.
example : (verifier.write.zip otherPurpose.write).countP (fun pair => pair.1 != pair.2) = 1 ∧
    verifier.write.length = otherPurpose.write.length := by
  decide +kernel
example : otherPurpose.digestNumber ≠ verifier.digestNumber := by
  rw [verifier_digest]
  decide +kernel

end QuodSchemesTests.RepeatedRound.Digest
