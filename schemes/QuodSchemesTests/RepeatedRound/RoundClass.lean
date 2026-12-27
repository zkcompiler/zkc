module

import Demonstrandum.Source.Round
import QuodSchemes.RepeatedRound.Datum
import QuodLibraryTests.Transport.Opening.Folding.Datum

/-!
# The class of rounds at descriptions in hand

Controls of the class of rounds (`Demonstrandum.Source.Round.isRound`) at descriptions that the
schemes and the units have. The kernel decides each.

- **The repeated round**: its loop calls the round, so the protocol is not one round. The round
  that it calls is one, and a plain one.
- **The folding test**: it is of today's exports and it is not one round, since the loop of its
  rounds commits to a message each round and carries a value of the prover.

Descriptions written for the controls of each condition of the class are in
`DemonstrandumTests.Source.Round.Controls`.
-/

namespace QuodSchemesTests.RepeatedRound.RoundClass

open Demonstrandum Demonstrandum.Source Quod.Datum

/-- The repeated round is not one round: its loop calls the round. -/
example : Round.isRound QuodSchemes.RepeatedRound.Repeated.linked = false := by decide +kernel

/-- The round that it calls is one, and a plain one. -/
example : Round.isPlain QuodSchemes.RepeatedRound.Round.linked = true := by decide +kernel

/-- The folding test is of today's exports, -/
example : Supported QuodLibraryTests.Transport.Opening.Folding.header
    QuodLibraryTests.Transport.Opening.Folding.foldingLinked := by decide +kernel

/-- and it is not one round: -/
example : Round.isRound QuodLibraryTests.Transport.Opening.Folding.foldingLinked = false := by
  decide +kernel

/-- of what everyone sees of it, the commitment, the weight, the number sent, the row of the
samples, the told check and the output are steps of a round, and the loop of its rounds, which
commit to a message each, is not. -/
example : (Round.publicView
      QuodLibraryTests.Transport.Opening.Folding.foldingLinked).body.steps.map Round.isStep =
    [true, true, false, true, true, true, true] := by decide +kernel

end QuodSchemesTests.RepeatedRound.RoundClass
