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
    0x70662e48a259c5b26ecfa49bed10b1e549a8ba0e4db528a051c4afb935cfa738 := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0xea839acd02d4128f840c8878a7427d8fe52c13d55967da0d6945c5a46823971e := by
  decide +kernel

/-- Code with the digest of the verifier is the verifier, or two of the sequences of bytes hashed
for the two collide. -/
example (other : Resolved) (same : other.digestNumber = verifier.digestNumber) :
    other = verifier ∨ CollisionIn other.inputs verifier.inputs :=
  Resolved.eq_or_collide_of_number same

end QuodSchemesTests.OpenedEntry.Digest
