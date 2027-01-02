module

import Demonstrandum.Source.Law.Round.LastCoin

/-!
Controls of `Law.argumentOfLast` and of `Law.ends_of_quiet`. The first asks that the wire draws a
challenge, and the second that it draws none. Each premise is needed.
-/

namespace DemonstrandumTests.Source.Law.Round.LastCoin

open Demonstrandum Demonstrandum.Source Demonstrandum.Source.Law Demonstrandum.Source.Round
open Quod.Datum

/-- Without a challenge the condition at the start does not give that the claim is valid. -/
example {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type} :
    (lastPoints (I := I) (At := At) False false [] fun _ => True).here :=
  Or.inr trivial

/-- With a challenge behind a message the rest of a block comes to what is false, whatever is asked
at the end of the wire: also where some values end it well. -/
example {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type}
    [∀ type, SampleableType (CoinOf I type)] (coins : Drawable v [.said .bool, .drawn .bool])
    (final : Values I At [.said .bool, .drawn .bool] → Prop) : ends coins final = pure False :=
  congrArg pure (propext ⟨fun held => Bool.false_ne_true held.1, False.elim⟩)

end DemonstrandumTests.Source.Law.Round.LastCoin
