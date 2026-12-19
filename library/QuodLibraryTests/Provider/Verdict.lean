module

public import QuodLibraryTests.Provider.Handlers
public import QuodLibrary.Provider.Verdict

/-!
# The decision under the answers and the verdict after the hearing at the tree's library

The instances of `QuodLibrary.Provider.answersAt` and of the laws over it at the library of the
tree's test (`L`), at the tree's commitment of one byte and the pair, with two handles of two
openings. The answers at the state of two handles answer the pair's query at the second handle
and the position 0 by the first opening of the root there, and refuse a position that no opening
of the root holds; a run under the typed answers from a state is the program under the answers
at that state, with the state beside its value.

The controls: the answers at a state pass the pair's receipt on; at a comparison that never
agrees they refuse the query that the tree's comparison answers.

The laws at a share of a commitment are instantiated at the tree's share and at the verdict of
code of the tree's test (`QuodLibraryTests.Tree.Provider.lawVerdict`), which is the verdict that
the law of a provider's code is stated at: the tree's stage, one handle of two openings, over
the library's vocabulary, where the answers are installed. At a claim and a transcript with a
typed state written, the decision under the answers is the stage's decision under the answers
at the state, and the verdict is that and then the checks of the state. The control of the
count of naturals: at one natural, where the stage has none, the verdict is a fault. The
premises on the vocabulary, the kind's shape and the installation have instances here and no
control.
-/

namespace QuodLibraryTests.Provider.Verdict

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Answers
open QuodLibraryTests.Provider.Receipt QuodLibraryTests.Provider.Handlers OracleSpec OracleComp

public section

-- The answers at two handles, at the query's node: through the second handle at the position
-- 0, the first opening of the root there.
example : answersAt agree pair.key Answers.twoHandles (.inl (queryNode 1 0)) =
    pure (10 : Nat) := rfl

-- At the position 1, only the second handle's openings hold it, through the first handle too.
example : answersAt agree pair.key Answers.twoHandles (.inl (queryNode 0 1)) =
    pure (21 : Nat) := rfl

-- Refused: no opening of the root holds the position 1.
example : answersAt agree pair.key Answers.oneHandle (.inl (queryNode 0 1)) =
    exit .reject := rfl

-- Controls. The answers at a state pass the pair's receipt on.
example (state : State) : answersAt agree pair.key state (.inl receiveNode) =
    perform receiveNode := rfl

-- At a comparison that never agrees, the query that the tree's comparison answers is refused.
example : answersAt (fun _ _ => false) pair.key Answers.twoHandles (.inl (queryNode 1 0)) =
    exit .reject := rfl

-- A run under the typed answers ends at the state it started from.
example {α : Type} (program : Process L α) (state : State) :
    (simulateQ (typedAnswers agree pair.key) program).run state =
      (·, state) <$> simulateQ (answersAt agree pair.key state) program :=
  typedAnswers_run agree pair.key program state

/-- The library's vocabulary holds itself. -/
theorem held : joint.holds joint = true := by decide +kernel

/-- The decision under the answers of the tree's test. -/
abbrev deciding : Resolved :=
  decidingUnder pairCode joint stage QuodLibraryTests.Tree.Provider.decision
    (answersOf pairCode joint 1 2 pair .nat 2) 1 2

-- The verdict of the tree's test is the verdict after the hearing over that decision, and the
-- vocabulary of the decision's code, which the verifier in hand is built over, is the
-- library's.
example : lawVerdict = verdictUnder pairCode joint stage deciding 1 2 := rfl

example : Deployment.codeVocabulary QuodLibraryTests.Tree.Provider.decision = joint := rfl

-- The decision under the answers, at a claim and a transcript with a typed state written: the
-- stage's decision under the answers at the state, and the state written beside its output.
example (claim said : Val L.carrier)
    (state : El L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 1 2)) :
    meaning L deciding [] [claim, .tuple [said, encode L.carrier _ state]] =
      (fun out => Val.tuple [out, encode L.carrier _ state]) <$>
        simulateQ (answersAt pairShare.agree pair.key state)
          (meaning L QuodLibraryTests.Tree.Provider.decision [] [claim, said]) := by
  obtain ⟨handler, installed⟩ := answersOf_installed L pairCode joint 1 2 pair .nat 2
    (by decide +kernel)
  exact pairShare.deciding_meaning joint stage _ 1 2 .nat 2 pairShaped held [] rfl installed
    claim said state

-- The verdict of the tree's test, at the same: that decision, and then the checks of the
-- state.
example (claim said : Val L.carrier)
    (state : El L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 1 2)) :
    meaning L lawVerdict [] [claim, .tuple [said, encode L.carrier _ state]] =
      simulateQ (answersAt pairShare.agree pair.key state)
          (meaning L QuodLibraryTests.Tree.Provider.decision [] [claim, said]) >>= fun out =>
        stateChecks pairShare.checks state >>= fun _ => pure out := by
  obtain ⟨handler, installed⟩ := answersOf_installed L pairCode joint 1 2 pair .nat 2
    (by decide +kernel)
  exact pairShare.verdict_meaning joint stage _ 1 2 .nat 2 pairShaped held [] rfl installed
    claim said state

-- Control of the count of naturals: at one natural, where the stage has none, the verdict is
-- a fault.
example (values : List (Val L.carrier)) : meaning L lawVerdict [3] values = exit .fault :=
  meaning_miscounted L values _ (by decide)

end

end QuodLibraryTests.Provider.Verdict
