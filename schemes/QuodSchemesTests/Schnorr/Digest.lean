module

import QuodSchemesTests.Schnorr.Programs
import Quod.Codec.Digest

/-!
# The digests of the Schnorr scheme

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). `scripts/check_digests.py` computes both again, outside
Lean, from the sequences of bytes in `digest-items.txt`.
-/

namespace QuodSchemesTests.Schnorr.Digest

open Quod.Datum QuodSchemesTests.Schnorr.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0xa44d237f021c37cdc673ee71a05d3240be3fbd06d320970febd97f3dc723c474 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x9175795fabcb27f19adcdcecf21e40cb22c4da51a0b6fddd55c690e9292bb3cc := by
  decide +kernel

end QuodSchemesTests.Schnorr.Digest
