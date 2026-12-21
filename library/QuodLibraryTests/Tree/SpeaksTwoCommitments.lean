module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at two commitments, at the stage of `QuodLibraryTests.Tree.Prover`, against
the compiled side of `QuodLibraryTests.Tree.Speaks`. The code's runs are one
conjunction, so that what they share is evaluated once. -/

namespace QuodLibraryTests.Tree.SpeaksTwoCommitments

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

-- At a reader of two handles, at the offset 2 of the line's hash: the speaking group that gives
-- the first handle is accepted; the one that gives the second handle says the same path, but the
-- code runs the decision on the transcript that it gives and the verifier rejects. The rejection
-- depends on the coin: at the offset 1 the verifier accepts that one too. After the positions
-- that its decision asked, the prover says the position zero at each handle, so it answers a
-- verifier's decision that asks that position at the first; the condition on what the program
-- gives, below, excludes this speaking group at every coin. **The control of the condition on
-- commitments**: at a reader of one handle, the code gives no proof of two commitments.
example : (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo false) 2 [5, 9, 4]).2 = some true ∧
    (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo true) 2 [5, 9, 4]).2 = some false ∧
    (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo true) 1 [5, 9, 4]).2 = some true ∧
    codeRun 1 hearerTwo (decisionAt 3 2) (speakerTwo false) 0 [5, 9, 4] = (none, none) := by
  decide +kernel

-- With the speaking group that gives the first handle, the compiled side passes and the program
-- gives the transcript of the hearing. The one that gives the second handle says the same path,
-- along which the hearing ends, and gives another transcript: **the control of the condition on
-- what the program gives**, which excludes it. Its compiled prover opens the queries of the
-- view returned, at the second commitment, as the code does, so the compiled decision's query
-- at the first is a refusal: the compiled side does not pass either. The case of a reader of
-- one handle is excluded by the condition that the hearing at names hears at most as many
-- commitments as the reader keeps handles.
example : compiledPasses hearerTwo (decisionAt 3 2) (speakerTwo false) [5, 9, 4] 1 = true := by
  decide +kernel
example : givesAt hearerTwo (decisionAt 3 2) (speakerTwo false) [5, 9, 4] 1 = true ∧
    endsAt hearerTwo (decisionAt 3 2) (speakerTwo true) [5, 9, 4] 1 = true ∧
    givesAt hearerTwo (decisionAt 3 2) (speakerTwo true) [5, 9, 4] 1 = false := by
  decide +kernel
example : compiledPasses hearerTwo (decisionAt 3 2) (speakerTwo true) [5, 9, 4] 1 = false := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksTwoCommitments
