module

public import Quod.Datum.Deployment
public import Quod.Datum.Resolved

/-!
# An instance of a scheme

An instance (`Instance`) is all that a verdict depends on, where each unit means what its pin in the
deployment says: the language that its code is read in, the closed deployment, the naturals and the
verifier. It has one digest (`Quod.Codec.Instance`), which a published theorem names and a user of a
verifier pins.

The prover, the relation, the goals and their bounds are not in it. A theorem says them, and
another prover or a better bound leaves the instance and its accepted proofs as they are.

Owed: the generation of keys of a scheme with a setup. Such a scheme has no instance here.
-/

namespace Quod.Datum

@[expose] public section

/-- The number of the language: which meaning code has, at which bytes an operation asks a hash and
which function the name of a hash stands for, and what a published statement says of code. A change
of one of them takes the next number, from the first release that is given out. No theorem ties the
number to them: an audit reports it with a digest of the declarations that say them. -/
def languageVersion : Nat := 0

/-- **All that a verdict on a claim and a proof depends on**, where each unit means what its pin in
the deployment says. -/
structure Instance where
  /-- The number of the language that the code is read in and that its hashes are asked in. -/
  language : Nat
  deployment : ClosedDeployment
  naturals : List Nat
  verifier : Resolved

end

end Quod.Datum
