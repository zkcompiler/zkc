module

import QuodSchemesTests.EqualRatio.Programs
import Quod.Codec.Digest

/-!
# The digests of the scheme of equal ratios

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). `scripts/check_digests.py` computes both again, outside
Lean, from the sequences of bytes in `digest-items.txt`.
-/

namespace QuodSchemesTests.EqualRatio.Digest

open Quod.Datum QuodSchemesTests.EqualRatio.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x2a29c0c65b52060102c9a5105b40401e588451909bac274c5448e3064bd65b15 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x5c48554eef19923e1c24e70cb4113d4b8da352932a57b537fccc17e421b25ce6 := by
  decide +kernel

end QuodSchemesTests.EqualRatio.Digest
