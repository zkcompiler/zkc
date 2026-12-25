module

public import QuodSchemes.EqualRatioLine.Installation

/-!
# The generated programs of equal ratio over the line

The programs whose digests `QuodSchemesTests.EqualRatioLine.Digest` pins and whose sequences of
bytes `scripts/check_digests.py --write` writes: those at a slot of 64 bytes, the least that reduces
to a number of elements of 255 bits. This module pins nothing, so it builds where a program is
another than the one whose digest is pinned.
-/

namespace QuodSchemesTests.EqualRatioLine.Programs

open Quod.Datum QuodSchemes.EqualRatioLine

@[expose] public section

/-- The generated verifier and prover at a slot of 64 bytes, which are the same over every field. -/
def verifier : Resolved := verifierCode 64
def prover : Resolved := proverCode 64

end

end QuodSchemesTests.EqualRatioLine.Programs
