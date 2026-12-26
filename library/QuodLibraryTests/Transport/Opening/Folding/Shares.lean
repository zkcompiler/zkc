module

public import QuodLibraryTests.Transport.Opening.Folding.Run
public import Demonstrandum.Bridge.Opening.Shares

/-! The shares of the two commitments of the folding description come from their code, at every
list of naturals: the test that the code gives is the check of the flat hash at a layer and of the
tree at the matrix, and the two programs that it gives are their commit and present. What is asked
of the two uses is decided on the data: the keys of the two kinds are apart, each code serves its
kind, the vocabulary declares the kinds, and the six programs are checked.

A control: with a second use at the key of a layer, the use of a label of that kind is the first
of the two, so the keys are asked to be apart. -/

namespace QuodLibraryTests.Transport.Opening.Folding

open Quod.Datum Demonstrandum Demonstrandum.Opening

@[expose] public section

/-- The setups of the two commitments: neither has one. -/
def setups : SetupsOf J uses := ((), (), ())

theorem apart : (uses.map (·.kind.key)).Nodup := by decide +kernel

theorem serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true := by decide +kernel

theorem declared : ∀ use ∈ uses, vocabulary.kind? use.kind.key = some use.kind := by
  decide +kernel

theorem checked : ∀ use ∈ uses, use.code.check.checked vocabulary false = true ∧
    use.code.commit.checked vocabulary false = true ∧
    use.code.present.checked vocabulary false = true := by decide +kernel

/-- The verifier's shares of the two commitments, at every list of naturals. -/
theorem checkShares : ∀ entry ∈ withSetups J setups,
    CheckShare J (groundsOf uses) (testOf J setups) entry.1 entry.2 :=
  checkShare_of_code setups apart serves declared fun use member => (checked use member).1

/-- The prover's shares of the two commitments, at every list of naturals. -/
theorem commitShares : ∀ entry ∈ withSetups J setups,
    CommitShare J (groundsOf uses) (programsOf J setups) entry.1 entry.2 :=
  commitShare_of_code setups apart serves declared fun use member => (checked use member).2

/-- Two uses at the key of a layer: the flat hash, then the code of the tree. -/
def twice : List Use := [⟨layer, uses[0].code⟩, ⟨layer, uses[1].code⟩]

example : ¬ (twice.map (·.kind.key)).Nodup := by decide +kernel

example : (entryAt? J (uses := twice) ((), (), ()) ⟨layer.key, [1], []⟩).map
      (·.1.code.evidence) = some uses[0].code.evidence ∧
    uses[1].code.evidence ≠ uses[0].code.evidence := by
  decide +kernel

end

end QuodLibraryTests.Transport.Opening.Folding
