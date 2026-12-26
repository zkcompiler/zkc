module

import QuodSchemesTests.OpenedEntry.Programs
import Quod.Codec.Digest

/-!
# The digests of the opened entry

The kernel computes the digest of the generated verifier and of the generated prover from their
code (`Quod.Datum.Resolved.digestNumber`). `scripts/check_digests.py` computes both again, outside
Lean, from the sequences of bytes in `digest-items.txt`.
-/

namespace QuodSchemesTests.OpenedEntry.Digest

open Quod.Datum QuodSchemesTests.OpenedEntry.Programs

/-- The digest of the verifier. -/
theorem verifier_digest : verifier.digestNumber =
    0x10e87638d8d074160aa1fb30980441c15f32cb52b1903289a7155fa2090c5030 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x7d6ec98837d4673cc568fcee9e15f22eed2bd14e7ad577c57d9e0e794753caa7 := by
  decide +kernel

/-- Code with the digest of the verifier is the verifier, or two of the sequences of bytes hashed
for the two collide. -/
example (other : Resolved) (same : other.digestNumber = verifier.digestNumber) :
    other = verifier ∨ CollisionIn other.inputs verifier.inputs :=
  Resolved.eq_or_collide_of_number same

end QuodSchemesTests.OpenedEntry.Digest
