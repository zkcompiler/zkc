module

import Demonstrandum.Source.Round
import QuodLibraryTests.Transport.Opening.Folding.Datum

/-!
# The folding test is not one round

A control of the class of rounds (`Demonstrandum.Source.Round.isRound`) at a description that the
units have. The folding test is of today's exports, and it is not one round, since the loop of its
rounds commits to a message each round and carries a value of the prover. The kernel decides it.

A loop that calls a round is asked at sum-check, in `QuodSchemesTests.SumCheck.Functions`, and
descriptions written for the controls of each condition of the class are in
`DemonstrandumTests.Source.Round.Controls`.
-/

namespace QuodSchemesTests.Record.RoundClass

open Demonstrandum.Source Quod.Datum
open QuodLibraryTests.Transport.Opening.Folding

example : Supported header foldingLinked := by decide +kernel

example : Round.isRound foldingLinked = false := by decide +kernel

/-- Of what everyone sees of it, the commitment, the weight, the number sent, the row of the
samples, the told check and the output are steps of a round, and the loop of its rounds, which
commit to a message each, is not. -/
example : (Round.publicView foldingLinked).body.steps.map Round.isStep =
    [true, true, false, true, true, true, true] := by decide +kernel

end QuodSchemesTests.Record.RoundClass
