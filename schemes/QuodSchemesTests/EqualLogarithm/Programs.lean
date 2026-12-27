module

public import QuodLibrary.Catalogue
public import QuodLibrary.Provers
public import QuodSchemes.EqualLogarithm.Datum
public import QuodSchemes.Record

/-!
# The generated programs of the equality of two logarithms

The text says the scheme as one record, and at the library's catalogue, with what makes provers
beside it, the record makes its instance and its prover (`Quod.Datum.Scheme.made`): the verifier and
the prover are generated from the protocol, and nothing is written of the deployment here. Their
digests are pinned in `QuodSchemesTests.EqualLogarithm.Digest`, and
`scripts/check_digests.py --write` writes their sequences of bytes. This module pins nothing, so it
builds where a program is another than the one whose digest is pinned.
-/

namespace QuodSchemesTests.EqualLogarithm.Programs

open Quod.Datum Demonstrandum QuodSchemes.EqualLogarithm

@[expose] public section

/-- The instance of the text's record at the library's catalogue, and its prover. -/
def deployed : Quod.Datum.Instance × Resolved :=
  (Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers).get (by decide +kernel)

/-- The generated verifier and prover. -/
def verifier : Resolved := deployed.1.verifier
def prover : Resolved := deployed.2

end

end QuodSchemesTests.EqualLogarithm.Programs
