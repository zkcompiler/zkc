module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at a decision that makes a handle itself and asks the vector behind it, at
the stage of `QuodLibraryTests.Tree.Prover`, against the compiled side of
`QuodLibraryTests.Tree.Speaks`. The code's runs are one conjunction, so that what they share is
evaluated once. -/

namespace QuodLibraryTests.Tree.SpeaksNamedHandle

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

-- Below the count of commitments the decision names the handle committed, and the code accepts;
-- past the count the code gives no proof.
example : (codeRun 1 (hearerAt 3) (namingDecision 0) (speakerAt 3) 0 [5, 9, 4]).2 = some true ∧
    codeRun 1 (hearerAt 3) (namingDecision 1) (speakerAt 3) 0 [5, 9, 4] = (none, none) := by
  decide +kernel

-- The compiled side agrees: it passes below the count, and past it the compiled decision finds
-- no commitment.
example : compiledPasses (hearerAt 3) (namingDecision 0) (honestSpeak [5, 9, 4]) 1 = true := by
  decide +kernel
example : compiledPasses (hearerAt 3) (namingDecision 1) (honestSpeak [5, 9, 4]) 1 = false := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksNamedHandle
