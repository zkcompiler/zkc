module

import QuodSchemesTests.EqualLogarithm.Programs
import Quod.Codec.Digest

/-!
# The digests of the equality of two logarithms

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have both programs, and
`scripts/check_native_cases.py` compares the digests that they have there with these.
-/

namespace QuodSchemesTests.EqualLogarithm.Digest

open Quod.Datum QuodSchemesTests.EqualLogarithm.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x54ba2880c446e065bb106acc2dd5788ec01e091012abcc1bfdef72afe842c257 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x88fcb5fb097e9819fb8315e61d039a4c2d2a234897f1c535a1cdef954b3eb273 := by
  decide +kernel

end QuodSchemesTests.EqualLogarithm.Digest
