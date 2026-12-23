module

public import QuodSchemes.OpenedEntry.Generated

/-!
# The generated programs of the opened entry

The programs whose digests `QuodSchemesTests.OpenedEntry.Digest` pins and whose sequences of bytes
`scripts/check_digests.py --write` writes. This module pins nothing, so it builds where a program
is another than the one whose digest is pinned.
-/

namespace QuodSchemesTests.OpenedEntry.Programs

open Quod.Datum QuodSchemes.OpenedEntry.Generated

@[expose] public section

/-- The generated verifier and prover. -/
def verifier : Resolved := verifierCode
def prover : Resolved := proverCode

end

end QuodSchemesTests.OpenedEntry.Programs
