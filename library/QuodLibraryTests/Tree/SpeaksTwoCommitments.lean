module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at two commitments, at the stage of `QuodLibraryTests.Tree.Prover`, against
the compiled side and the tie of `QuodLibraryTests.Tree.Speaks`. The code's runs are one
conjunction, so that what they share is evaluated once. -/

namespace QuodLibraryTests.Tree.SpeaksTwoCommitments

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

-- At a reader of two handles, at the offset 3 of the line's hash, whose coin is 1: the speaking
-- group that gives the first handle is accepted; the one that gives the second handle says the
-- same path, but the code runs the decision on the transcript that it gives and the verifier
-- rejects. **The control of the condition on commitments**: at a reader of one handle, the code
-- gives no proof of two commitments.
example : (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo false) 3 [5, 9, 4]).2 = some true ∧
    (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo true) 3 [5, 9, 4]).2 = some false ∧
    codeRun 1 hearerTwo (decisionAt 3 2) (speakerTwo false) 0 [5, 9, 4] = (none, none) := by
  decide +kernel

-- The compiled side passes, and the speaking group that gives the first handle is tied. The one
-- that gives the second handle says the same path, so a tie of paths alone would hold, but the
-- tie pins the transcript given, and fails. So the case of the second handle is excluded by the
-- tie, and the case of a reader of one handle by the condition that the hearing at names hears at
-- most as many commitments as the reader keeps handles.
example : compiledPasses hearerTwo (decisionAt 3 2) (twoSpeak [5, 9, 4]) 1 = true := by
  decide +kernel
example : tieAt hearerTwo (decisionAt 3 2) (speakerTwo false) (twoSpeak [5, 9, 4]) [5, 9, 4] 1 =
    true ∧
    tieAt hearerTwo (decisionAt 3 2) (speakerTwo true) (twoSpeak [5, 9, 4]) [5, 9, 4] 1 =
      false := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksTwoCommitments
