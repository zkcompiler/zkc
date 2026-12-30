module

import QuodSchemesTests.Schnorr.Programs
import Quod.Codec.Digest

/-!
# The digests of the Schnorr scheme

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have both programs, and
`scripts/check_native_cases.py` compares the digests that they have there with these.
-/

namespace QuodSchemesTests.Schnorr.Digest

open Quod.Datum QuodSchemesTests.Schnorr.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x6e80efdb105e3fa9883379058c50159219965cabb4c475ca1ae6dc92bcd17e87 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0xce0afae34ba4d68384fbcf0e54a3801a9c9b864e721f493c3f6ed02d67c3af38 := by
  decide +kernel

end QuodSchemesTests.Schnorr.Digest
