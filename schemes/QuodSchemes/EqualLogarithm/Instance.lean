module

public import QuodLibrary.Catalogue
public import QuodLibrary.Provers
public import QuodSchemes.EqualLogarithm.Datum
public import QuodSchemes.Record

/-!
# The instance of the equality of two logarithms

The text says the scheme as one record (`Line.scheme`). At the library's catalogue, with what makes
provers beside it, the record makes its instance and its prover (`Quod.Datum.Scheme.made`): the
verifier and the prover are generated from the protocol, and nothing is written of the deployment
here. The published statements are of this instance, and the tests pin the digests of its two
programs. This module pins nothing and proves nothing, so it builds where a program is another
than the one whose digest is pinned.
-/

namespace QuodSchemes.EqualLogarithm

open Quod.Datum Demonstrandum

@[expose] public section

/-- **The instance and the prover that the record makes**, at the library's catalogue. -/
def deployed : Instance × Resolved :=
  (Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers).get (by decide +kernel)

end

end QuodSchemes.EqualLogarithm
