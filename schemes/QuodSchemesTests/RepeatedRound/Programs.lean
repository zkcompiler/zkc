module

public import QuodSchemes.RepeatedRound.Installation

/-!
# The generated programs of the repeated round

The programs whose digests `QuodSchemesTests.RepeatedRound.Digest` pins. The cases of the native
side have them. This module pins nothing, so `just cases` writes them where a program is another
than the one whose digest is pinned.
-/

namespace QuodSchemesTests.RepeatedRound.Programs

open Quod.Datum QuodSchemes.RepeatedRound

@[expose] public section

/-- The generated verifier and prover, which are the same at every count and top value. -/
def verifier : Resolved := verifierCode
def prover : Resolved :=
  ((scheme 0 0).prover vocabulary overLine).get (by decide +kernel)

end

end QuodSchemesTests.RepeatedRound.Programs
