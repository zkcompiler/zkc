module

import QuodSchemesTests.EqualRatioLine.Programs
import Quod.Codec.Digest

/-!
# The digests of equal ratio over the line

The kernel computes the digest of the generated verifier and of the generated prover, at a slot of
64 bytes, from their code (`Quod.Datum.Resolved.digestNumber`). `scripts/check_digests.py` computes
both again, outside Lean, from the sequences of bytes in `digest-items.txt`.
-/

namespace QuodSchemesTests.EqualRatioLine.Digest

open Quod.Datum QuodSchemes.EqualRatioLine QuodSchemesTests.EqualRatioLine.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x4577df9c36a275ba973685a2fdf2497ce7a48dcd3e2cf4005c3a042c3c0a4829 := by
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
