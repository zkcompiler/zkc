module

public import QuodSchemes.EqualLogarithm.Instance

/-!
# The generated programs of the equality of two logarithms

The verifier and the prover of the instance that the record of the text makes
(`QuodSchemes.EqualLogarithm.deployed`). Their digests are pinned in
`QuodSchemesTests.EqualLogarithm.Digest`, and `scripts/check_digests.py --write` writes their
sequences of bytes. This module pins nothing, so it builds where a program is another than the one
whose digest is pinned.
-/

namespace QuodSchemesTests.EqualLogarithm.Programs

open Quod.Datum Demonstrandum QuodSchemes.EqualLogarithm

@[expose] public section

/-- The generated verifier and prover. -/
def verifier : Resolved := deployed.1.verifier
def prover : Resolved := deployed.2

end

end QuodSchemesTests.EqualLogarithm.Programs
