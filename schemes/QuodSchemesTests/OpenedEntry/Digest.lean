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
    0x6f1dddedccaa6c6841945a8c6eefae3f742d75cbe339b815a309c3d49e62ccf5 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0x958159b2abe7bb788cec01a25c1e5f1b2942b6fb6ab4132116395ba66a35cb5d := by
  decide +kernel

/-- Code with the digest of the verifier is the verifier, or two of the sequences of bytes hashed
for the two collide. -/
example (other : Resolved) (same : other.digestNumber = verifier.digestNumber) :
    other = verifier ∨ CollisionIn other.inputs verifier.inputs :=
  Resolved.eq_or_collide_of_number same

end QuodSchemesTests.OpenedEntry.Digest
