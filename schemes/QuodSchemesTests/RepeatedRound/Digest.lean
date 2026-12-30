module

import QuodSchemesTests.RepeatedRound.Programs
import Quod.Codec.Digest

/-!
# The digests of the repeated round

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have both programs, and
`scripts/check_native_cases.py` compares the digests that they have there with these.
-/

namespace QuodSchemesTests.RepeatedRound.Digest

open Quod.Datum QuodSchemesTests.RepeatedRound.Programs
open QuodLibrary.Transport QuodSchemes.RepeatedRound

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0xacf5f9c375057e1cbfd7ea7a9c1b160ff4fd2d1d4a062e3e6fbaaf26eb3b2e99 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434 := by
  decide +kernel

/-- The verifier at another purpose, whose one byte is the only byte of the code that differs. -/
def otherPurpose : Resolved :=
  lineInstance (lineRoot [3]) 0 1 1 hearer decision 2
    [Repeated.description.signature.claim, Repeated.description.signature.transcript,
      Repeated.description.signature.output]

-- One byte of code changed gives another digest.
example : (verifier.write.zip otherPurpose.write).countP (fun pair => pair.1 != pair.2) = 1 ∧
    verifier.write.length = otherPurpose.write.length := by
  decide +kernel
example : otherPurpose.digestNumber ≠ verifier.digestNumber := by
  rw [verifier_digest]
  decide +kernel

end QuodSchemesTests.RepeatedRound.Digest
