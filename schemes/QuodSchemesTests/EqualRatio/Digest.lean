module

import QuodSchemesTests.EqualRatio.Programs
import Quod.Codec.Digest

/-!
# The digests of the scheme of equal ratios

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have both programs, and
`scripts/check_native_cases.py` compares the digests that they have there with these.
-/

namespace QuodSchemesTests.EqualRatio.Digest

open Quod.Datum QuodSchemesTests.EqualRatio.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0xd6152ce050cd51364a8d637394918357323da9e1f3a6eb4a8ab0e01fb5138248 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x5c48554eef19923e1c24e70cb4113d4b8da352932a57b537fccc17e421b25ce6 := by
  decide +kernel

end QuodSchemesTests.EqualRatio.Digest
