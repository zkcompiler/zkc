module

import Demonstrandum.Source.Law.Round.LastCoin

/-!
A control of `Law.argumentOfLast`: its premise that the wire draws a challenge is needed.
-/

namespace DemonstrandumTests.Source.Law.Round.LastCoin

open Demonstrandum Demonstrandum.Source Demonstrandum.Source.Law Demonstrandum.Source.Round
open Quod.Datum

/-- Without a challenge the condition at the start does not give that the claim is valid. -/
example {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type} :
    (lastPoints (I := I) (At := At) False false [] fun _ => True).here :=
  Or.inr trivial

end DemonstrandumTests.Source.Law.Round.LastCoin
