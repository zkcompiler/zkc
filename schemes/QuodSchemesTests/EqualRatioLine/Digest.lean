module

import QuodSchemesTests.EqualRatioLine.Programs
import Quod.Codec.Digest

/-!
# The digests of equal ratio over the line

The kernel computes the digest of the generated verifier and of the generated prover, at a slot of
64 bytes, from their code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have
both programs, and `scripts/check_native_cases.py` compares the digests that they have there with
these.
-/

namespace QuodSchemesTests.EqualRatioLine.Digest

open Quod.Datum QuodSchemes.EqualRatioLine QuodSchemesTests.EqualRatioLine.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x59469c317fc07b2c0fb5621f20bdf8d85ff1dc6802d71f842f08f916caa1f057 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a := by
  decide +kernel

-- The code holds the width: at a slot of 8 bytes each program has another digest.
example : (verifierCode 8).digestNumber ≠ verifier.digestNumber := by
  rw [verifier_digest]
  decide +kernel
example : (proverCode 8).digestNumber ≠ prover.digestNumber := by
  rw [prover_digest]
  decide +kernel

end QuodSchemesTests.EqualRatioLine.Digest
