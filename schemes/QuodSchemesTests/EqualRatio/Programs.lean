module

public import QuodSchemes.EqualRatio.Generated

/-!
# The generated programs of the scheme of equal ratios

The programs whose digests `QuodSchemesTests.EqualRatio.Digest` pins and whose sequences of bytes
`scripts/check_digests.py --write` writes. This module pins nothing, so it builds where a program
is another than the one whose digest is pinned.
-/

namespace QuodSchemesTests.EqualRatio.Programs

open Quod.Datum QuodSchemes.EqualRatio

@[expose] public section

/-- The generated verifier and prover. -/
def verifier : Resolved := linkedVerify
def prover : Resolved := linkedProve

end

end QuodSchemesTests.EqualRatio.Programs
