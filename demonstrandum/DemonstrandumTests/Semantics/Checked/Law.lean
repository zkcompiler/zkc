module

import Demonstrandum.Semantics.Checked.Law
import DemonstrandumTests.Statement.EqualRatioScheme

/-! The law of checked code, on the code of a scheme: the verifier of the equal-ratio scheme,
with its slot filled, and the prover. Each is checked by computation, and the law gives that
its meaning never ends with a fault, stays within the interface of its signature, and gives
a value of its result type. The interpreter's tests apply the law to a body under a
package. -/

namespace DemonstrandumTests.Semantics.Checked.Law

open Demonstrandum Quod.Datum

section EqualRatio

open DemonstrandumTests.Statement.EqualRatioScheme

variable (I : Interpretation DemonstrandumTests.Statement.EqualRatioScheme.vocabulary)

-- The verifier of the scheme, with its check filled in, at every proof that reads at the
-- proof's type: no fault, and no operation beside the challenge.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedVerify.signature.parameters) values) :
    Safe I (keyed I linkedVerify.signature.interface.keys)
      (Reads I (linkedVerify.signature.result.eval [] [] []))
      (meaning I linkedVerify [] values) :=
  meaning_safe I false linkedVerify (by decide +kernel) (by decide +kernel) [] values rfl typed

-- The prover of the scheme.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedProve.signature.parameters) values) :
    Safe I (keyed I linkedProve.signature.interface.keys)
      (Reads I (linkedProve.signature.result.eval [] [] []))
      (meaning I linkedProve [] values) :=
  meaning_safe I false linkedProve (by decide +kernel) (by decide +kernel) [] values rfl typed

-- Code that the check refuses is outside the law: a body that gives a position with nothing
-- in scope is refused, and its meaning ends with a fault, so it is not safe.
def nothingInScope : Resolved :=
  .mk { vocabulary := ⟨[], [], [], []⟩, families := [], interfaces := [], slots := [],
        packages := [], signature := ⟨0, [], .bool, ⟨[], []⟩⟩, body := .mk [] 0 }
    0 [] [] [] []

example : nothingInScope.checked false = false := by decide +kernel

example : ¬ Safe I (keyed I nothingInScope.signature.interface.keys)
    (Reads I (nothingInScope.signature.result.eval [] [] [])) (meaning I nothingInScope [] []) :=
  fun safe => safe rfl

end EqualRatio

end DemonstrandumTests.Semantics.Checked.Law
