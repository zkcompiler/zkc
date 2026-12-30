module

import QuodSchemesTests.OpenedEntry.Programs
import Quod.Codec.Digest

/-!
# The digests of the opened entry

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have both programs, and
`scripts/check_native_cases.py` compares the digests that they have there with these.
-/

namespace QuodSchemesTests.OpenedEntry.Digest

open Quod.Datum QuodSchemesTests.OpenedEntry.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x8edcd8f12b21c2fe05e42fcb52131ba2a0456153ba96c64d6b79397f5c663633 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5 := by
  decide +kernel

/-- Code with the digest of the verifier is the verifier, or two of the sequences of bytes hashed
for the two collide. -/
example (other : Resolved) (same : other.digestNumber = verifier.digestNumber) :
    other = verifier ∨ CollisionIn other.inputs verifier.inputs :=
  Resolved.eq_or_collide_of_number same

end QuodSchemesTests.OpenedEntry.Digest
