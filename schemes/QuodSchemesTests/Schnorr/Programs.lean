module

public import QuodSchemes.Schnorr.Spec

/-!
# The generated programs of the Schnorr scheme

The programs whose digests `QuodSchemesTests.Schnorr.Digest` pins. The cases of the native side
have them. This module pins nothing, so `just cases` writes them where a program is another than the
one whose digest is pinned.
-/

namespace QuodSchemesTests.Schnorr.Programs

open Quod.Datum Demonstrandum QuodSchemes.Schnorr

@[expose] public section

/-- The generated verifier and prover, which are the same at every order of the group. -/
def verifier : Resolved :=
  ((scheme 0).verifier vocabulary .transcript).get (by decide +kernel)
def prover : Resolved :=
  ((scheme 0).prover vocabulary .transcript).get (by decide +kernel)

end

end QuodSchemesTests.Schnorr.Programs
