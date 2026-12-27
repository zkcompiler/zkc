module

public import QuodLibraryTests.Transport.Opening.Folding.Run
public import QuodLibrary.Transport.Opening.Shares

/-! The shares of the two commitments of the folding description come from their code, at every
list of naturals: the test that the code gives is the check of the flat hash at a layer and of the
tree at the matrix, and the two programs that it gives are their commit and present. What is asked
of the two uses is had from the two wrappers in hand, which are checked code: the package that
checks the commitments and the package that commits are checked with them, so the keys of the two
kinds are apart, the vocabulary of the uses holds and the six programs are checked. That each code
serves its kind and that the vocabulary declares the kinds is decided on the data.

A control: with a second use at the key of a layer, the use of a label of that kind is the first
of the two, and the package that checks the commitments of the two is refused, since it provides
the receive of a layer twice. -/

namespace QuodLibraryTests.Transport.Opening.Folding

open Quod.Datum Demonstrandum Demonstrandum.Opening
open QuodLibrary.Commitment QuodLibrary.Transport

@[expose] public section

/-- The setups of the two commitments: neither has one. -/
def setups : SetupsOf J uses := ((), (), ())

theorem serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true := by decide +kernel

/-- What a prover runs of each use serves its kind beside the code. -/
theorem fits : ∀ use ∈ uses, (runs use).serves use.code vocabulary use.kind = true := by
  decide +kernel

/-- The package that checks the two commitments is checked, as a part of the verifier in hand. -/
theorem checking : (checkingInHand vocabulary uses).checked vocabulary false = true :=
  checking_checked vocabulary root 0 1 4 hearer decision reader 3 [unit, transcript, unit]
    (by decide +kernel)

/-- The package that commits is checked, as a part of the sender in hand. -/
theorem committing : (committingInHand vocabulary committed).checked vocabulary false = true :=
  committing_checked vocabulary [] root 0 1 4 speaker decision reader 3 [0, 1]
    [unit, witness, transcript, unit, .tuple [unit]] (by decide +kernel)

/-- The verifier's shares of the two commitments, at every list of naturals. -/
theorem checkShares : ∀ entry ∈ withSetups J setups,
    CheckShare J (groundsOf uses) (testOf J setups) entry.1 entry.2 :=
  checkShares_inHand J vocabulary serves setups checking

/-- The prover's shares of the two commitments, at every list of naturals. -/
theorem commitShares : ∀ entry ∈ withSetups J setups,
    CommitShare J (groundsOf uses) (programsOf J setups runs) ⟨entry.1, runs entry.1⟩ entry.2 :=
  commitShares_inHand J vocabulary runs serves fits setups (committed_eq.symm ▸ committing)

-- The keys of the two kinds are apart, from either package.
example : (uses.map (·.kind.key)).Nodup := apart_of_checking vocabulary checking
example : (uses.map (·.kind.key)).Nodup := apart_of_committing vocabulary committing

-- The vocabulary of the uses holds, from either package.
example : vocabulary.holds vocabulary = true := holds_of_checking vocabulary checking
example : vocabulary.holds vocabulary = true := holds_of_committing vocabulary committing

/-- Two uses at the key of a layer: the flat hash, then the code of the tree. -/
def twice : List Use := [⟨layer, uses[0].code⟩, ⟨layer, uses[1].code⟩]

example : ¬ (twice.map (·.kind.key)).Nodup := by decide +kernel

example : (entryAt? J (uses := twice) ((), (), ()) ⟨layer.key, [1], []⟩).map
      (·.1.code.evidence) = some uses[0].code.evidence ∧
    uses[1].code.evidence ≠ uses[0].code.evidence := by
  decide +kernel

-- The package that checks the commitments of the two is refused at its operations.
example : (checkingPackage vocabulary twice).check = .error (.order "operations") := by
  decide +kernel
example : (checkingInHand vocabulary twice).checked vocabulary = false := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Folding
