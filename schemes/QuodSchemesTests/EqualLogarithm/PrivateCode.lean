module

import QuodSchemesTests.EqualLogarithm.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The verifier of the equality of two logarithms, and the private code of its prover
(`QuodSchemesTests.Unmoved`), over what the library's catalogue gives for the deployment of the
text. -/

namespace QuodSchemesTests.EqualLogarithm.PrivateCode

open Quod.Datum Demonstrandum QuodSchemesTests.EqualLogarithm.Programs QuodSchemes.EqualLogarithm

/-- Whether the verifier is unmoved at the vocabulary that the catalogue means by the choices of a
deployment and at the deployment that it makes of them, where a block has so many coins. -/
def unmovedOver (choices : DeploymentChoices) (coins : Nat) : Bool :=
  (QuodLibrary.catalogue.assembly choices coins).any fun meant =>
    Unmoved (Line.scheme.checkedAt []) meant.1
      (QuodLibrary.catalogue.deployment QuodLibrary.provers choices coins
        meant.2.library.interpretation.ranks.sizes)
      verifier prover

theorem unmoved : unmovedOver Line.choices 1 = true := by decide +kernel

end QuodSchemesTests.EqualLogarithm.PrivateCode
