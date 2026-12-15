module

public import QuodLibraryTests.Tree.Speaks

/-! The code's runs at a hearer that makes its handle itself, at the stage of
`QuodLibraryTests.Tree.Prover`, against the compiled side and the tie of
`QuodLibraryTests.Tree.Speaks`. The code's runs are one conjunction, so that what they share is
evaluated once. -/

namespace QuodLibraryTests.Tree.SpeaksOwnHandle

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibraryTests.Tree.Prover QuodLibraryTests.Tree.Speaks

-- The code's runs: with a speaking group that makes its handle too and a decision that asks
-- nothing, the code accepts with an empty proof; with a decision that asks the handle, the code
-- gives no proof; with the honest speaking group, the code's verifier rejects the proof.
example : codeRun 1 forgingHearer ignoringDecision forgingSpeaker 1 [5, 9, 4] =
      (some [], some true) ∧
    codeRun 1 forgingHearer (decisionAt 3 2) forgingSpeaker 0 [5, 9, 4] = (none, none) ∧
    (codeRun 1 forgingHearer (decisionAt 3 2) (speakerAt 3) 1 [5, 9, 4]).2 = some false := by
  decide +kernel

-- With the speaking group that makes its handle too, the tie holds, and the two sides agree:
-- with the decision that asks nothing both accept; with the decision that asks the handle, the
-- compiled decision finds no commitment of it.
example : tieAt forgingHearer ignoringDecision forgingSpeaker silentSpeak [5, 9, 4] 1 = true := by
  decide +kernel
example : compiledPasses forgingHearer ignoringDecision silentSpeak 1 = true := by decide +kernel
example : compiledPasses forgingHearer (decisionAt 3 2) silentSpeak 1 = false := by decide +kernel

-- With the honest speaking group, whose path says a commitment, the path is not the hearing's,
-- which hears none: the tie fails.
example : tieAt forgingHearer (decisionAt 3 2) (speakerAt 3) silentSpeak [5, 9, 4] 1 = false := by
  decide +kernel

end QuodLibraryTests.Tree.SpeaksOwnHandle
