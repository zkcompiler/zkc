module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at the honest hearer of the stage of `QuodLibraryTests.Tree.Prover`, against
the compiled side and the tie of `QuodLibraryTests.Tree.Speaks`: the honest stage, a speaking
group that makes its handle through a package of its own, and a decision that provides the kind's
query itself. The code's runs are one conjunction, so that what they share is evaluated once. -/

namespace QuodLibraryTests.Tree.SpeaksHonestHearer

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

-- The code's runs: the honest stage accepts at the offsets 0 and 1 of the line's hash, whose
-- coins are 0 and 1 (at the offset 2 and the coin 2 in `QuodLibraryTests.Tree.Prover`); with the
-- speaking group that says its handle through a package of its own, the code gives no proof; with
-- the decision that provides the kind's query itself, the code accepts.
example : (codeRun 1 (hearerAt 3) (decisionAt 3 2) (speakerAt 3) 0 [5, 9, 4]).2 = some true ∧
    (codeRun 1 (hearerAt 3) (decisionAt 3 2) (speakerAt 3) 1 [5, 9, 4]).2 = some true ∧
    codeRun 1 (hearerAt 3) (decisionAt 3 2) forgingSpeaker 0 [5, 9, 4] = (none, none) ∧
    (codeRun 1 (hearerAt 3) ownQueryDecision (speakerAt 3) 0 [5, 9, 4]).2 = some true := by
  decide +kernel

-- The speaking group that says its handle through a package of its own: its path at names holds
-- no oracle message, so it is tied to no prover that the hearing at names, which hears a
-- commitment first, ends with.
example : tieAt (hearerAt 3) (decisionAt 3 2) forgingSpeaker (honestSpeak [5, 9, 4]) [5, 9, 4] 2 =
    false := by
  decide +kernel

-- The decision that provides the kind's query itself: the compiled side accepts too.
example : compiledPasses (hearerAt 3) ownQueryDecision (honestSpeak [5, 9, 4]) 0 = true := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksHonestHearer
