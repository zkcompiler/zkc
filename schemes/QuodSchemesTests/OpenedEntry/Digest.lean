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
    0x16379800f1783c1bc7a9e1a27f8e9f9d4674603c423ebfb83d06f2e4476c4a6e := by
  decide +kernel

/-- The digest of the prover. -/
theorem prover_digest : prover.digestNumber =
    0xc22d961cab90ae6799948a709e4bd7a06019b4357508a7caa1ca9fa4dd717d42 := by
  decide +kernel

/-- Code with the digest of the verifier is the verifier, or two of the sequences of bytes hashed
for the two collide. -/
example (other : Resolved) (same : other.digestNumber = verifier.digestNumber) :
    other = verifier ∨ CollisionIn other.inputs verifier.inputs :=
  Resolved.eq_or_collide_of_number same

end QuodSchemesTests.OpenedEntry.Digest
