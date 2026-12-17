module

import Demonstrandum.Source.Decision.Tree
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach
import DemonstrandumTests.Support.Sources

/-! The decision of a description as the fold of the view of no role, on descriptions written by
hand. The fold reads the transcript entry by entry and runs the told checks; read as deciding,
it is the decision that projection gives on accepted transcripts, on a failed check, on the
wrong arm of a branch, on a case out of range, on a malformed transcript, through a call, and on
values that all compute by a call, that a loop carries or reads over, that a branch yields or
that a child outputs, which is `Demonstrandum.Source.decision_code` at these instances. At other
than the naturals of the description both fail, which the theorem says too. -/

namespace DemonstrandumTests.Source.Decides

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

/-- The interpretation of the tests. -/
abbrev I := interpretation

/-- The decision that projection gives, read as deciding; a failure where there is none. -/
def decided (root : ResolvedDescription) (sizes : List Nat) (claim transcript : Val I.carrier) :
    OptionT (OracleComp (Asks I)) (Val I.carrier) :=
  match root.program? vocabulary .decide with
  | some decision => decidingOf I (meaning I decision sizes [claim, transcript])
  | none => failure

/-- The decision fold, read as deciding. -/
def accepted (root : ResolvedDescription) (sizes : List Nat) (claim transcript : Val I.carrier) :
    OptionT (OracleComp (Asks I)) (Val I.carrier) :=
  decidingOf I (linkedDecision I root sizes claim transcript)

/-- The output claim of the descriptions of the tests. -/
abbrev unitValue : Val I.carrier := .tuple []

/-! ## The fold against the decision's code -/

-- The challenge: the told check passes where the second bit equals the coin.
example : decided challengeLinked [] unitValue (.tuple [.bool true, .bool false, .bool false]) =
    pure unitValue := by kernel_rfl
example : accepted challengeLinked [] unitValue (.tuple [.bool true, .bool false, .bool false]) =
    pure unitValue := by kernel_rfl

-- A failed check rejects.
example : decided challengeLinked [] unitValue (.tuple [.bool true, .bool true, .bool false]) =
    failure := by kernel_rfl
example : accepted challengeLinked [] unitValue (.tuple [.bool true, .bool true, .bool false]) =
    failure := by kernel_rfl

-- A transcript with an entry missing fails.
example : decided challengeLinked [] unitValue (.tuple [.bool true, .bool true]) = failure := by
  kernel_rfl
example : accepted challengeLinked [] unitValue (.tuple [.bool true, .bool true]) = failure := by
  kernel_rfl

/-- A transcript of two rounds of `echo`. -/
def twoRounds (said drawn saidAgain drawnAgain : Bool) : Val I.carrier :=
  .tuple [.sequence #[.tuple [.bool said, .bool drawn], .tuple [.bool saidAgain, .bool drawnAgain]]]

-- The rounds: a false claim passes where every drawn bit equals the said one.
example : decided echoLinked [2] (.bool false) (twoRounds true true false false) =
    pure unitValue := by kernel_rfl
example : accepted echoLinked [2] (.bool false) (twoRounds true true false false) =
    pure unitValue := by kernel_rfl
example : decided echoLinked [2] (.bool false) (twoRounds true true false true) = failure := by
  kernel_rfl
example : accepted echoLinked [2] (.bool false) (twoRounds true true false true) = failure := by
  kernel_rfl

-- A true claim passes every round.
example : decided echoLinked [2] (.bool true) (twoRounds true false false true) =
    pure unitValue := by kernel_rfl
example : accepted echoLinked [2] (.bool true) (twoRounds true false false true) =
    pure unitValue := by kernel_rfl

-- A round rejects before a round that is missing is read, in both.
example : decided echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool false]]]) = failure := by kernel_rfl
example : accepted echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool false]]]) = failure := by kernel_rfl

-- A round that passes, then one missing: a failure.
example : decided echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = failure := by kernel_rfl
example : accepted echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = failure := by kernel_rfl

-- A transcript that is no tuple: a failure.
example : decided echoLinked [2] (.bool false) (.bool true) = failure := by kernel_rfl
example : accepted echoLinked [2] (.bool false) (.bool true) = failure := by kernel_rfl

/-- A transcript of `twoCoins` with the heard variant and the entry of the branch. -/
def twoCoinsHeard (variant arm : Val I.carrier) : Val I.carrier :=
  .tuple [.tuple [], .bool true, .bool false, variant, arm]

-- The arm that the heard variant selects, with the inner arm that its payload selects.
example : decided (alone twoCoins) [] unitValue (twoCoinsHeard (.inject 1 (.bool true))
    (.inject 1 (.tuple [.inject 1 (.tuple [.bool true])]))) = pure unitValue := by
  kernel_rfl
example : accepted (alone twoCoins) [] unitValue (twoCoinsHeard (.inject 1 (.bool true))
    (.inject 1 (.tuple [.inject 1 (.tuple [.bool true])]))) = pure unitValue := by
  kernel_rfl

-- The entry of another arm rejects, outside and inside.
example : decided (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 0 (.tuple []))) = failure := by kernel_rfl
example : accepted (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 0 (.tuple []))) = failure := by kernel_rfl
example : decided (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 1 (.tuple [.inject 0 (.tuple [])]))) =
    failure := by kernel_rfl
example : accepted (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 1 (.tuple [.inject 0 (.tuple [])]))) =
    failure := by kernel_rfl

-- A case beyond the arms: a failure.
example : decided (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 2 (.tuple []))) = failure := by kernel_rfl
example : accepted (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 2 (.tuple []))) = failure := by kernel_rfl

-- A branch on the claim.
example : decided (alone onClaim) [] (.bool true) (.tuple [.inject 1 (.tuple [.bool false])]) =
    pure unitValue := by kernel_rfl
example : accepted (alone onClaim) [] (.bool true) (.tuple [.inject 1 (.tuple [.bool false])]) =
    pure unitValue := by kernel_rfl
example : decided (alone onClaim) [] (.bool true) (.tuple [.inject 0 (.tuple [])]) = failure := by
  kernel_rfl
example : accepted (alone onClaim) [] (.bool true) (.tuple [.inject 0 (.tuple [])]) = failure := by
  kernel_rfl

-- Unlike: a call, which is the decision of the child on its entry.
example : decided callerLinked [] unitValue (.tuple [.tuple [.tuple [], .bool true]]) =
    pure unitValue := by kernel_rfl
example : accepted callerLinked [] unitValue (.tuple [.tuple [.tuple [], .bool true]]) =
    pure unitValue := by kernel_rfl
example : decided callerLinked [] unitValue (.tuple [.bool true]) = failure := by kernel_rfl
example : accepted callerLinked [] unitValue (.tuple [.bool true]) = failure := by kernel_rfl

-- A computation of all roles that stops: both fail.
example : decided (alone stopping) [] unitValue (.tuple [.bool true, .bool false]) = failure := by
  kernel_rfl
example : accepted (alone stopping) [] unitValue (.tuple [.bool true, .bool false]) =
    failure := by kernel_rfl

/-! ### Values carried, read over, yielded and called -/

-- A value that all compute by a call, which a told check reads.
example : decided sharedCallLinked [] unitValue (.tuple [.bool true, .bool true]) =
    pure unitValue := by kernel_rfl
example : accepted sharedCallLinked [] unitValue (.tuple [.bool true, .bool true]) =
    pure unitValue := by kernel_rfl
example : decided sharedCallLinked [] unitValue (.tuple [.bool true, .bool false]) = failure := by
  kernel_rfl
example : accepted sharedCallLinked [] unitValue (.tuple [.bool true, .bool false]) =
    failure := by kernel_rfl
example : decided sharedCallLinked [] unitValue (.tuple [.bool true]) = failure := by kernel_rfl
example : accepted sharedCallLinked [] unitValue (.tuple [.bool true]) = failure := by
  kernel_rfl

-- A loop that carries a public value, read after the loop: only the last round counts.
example : decided carriedLoopLinked [2] unitValue (twoRounds true false true true) =
    pure unitValue := by kernel_rfl
example : accepted carriedLoopLinked [2] unitValue (twoRounds true false true true) =
    pure unitValue := by kernel_rfl
example : decided carriedLoopLinked [2] unitValue (twoRounds true true true false) = failure := by
  kernel_rfl
example : accepted carriedLoopLinked [2] unitValue (twoRounds true true true false) =
    failure := by kernel_rfl
example : decided carriedLoopLinked [2] unitValue
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = failure := by kernel_rfl
example : accepted carriedLoopLinked [2] unitValue
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = failure := by kernel_rfl

-- At no round the carried value is its start.
example : decided carriedLoopLinked [0] unitValue (.tuple [.sequence #[]]) =
    pure unitValue := by kernel_rfl
example : accepted carriedLoopLinked [0] unitValue (.tuple [.sequence #[]]) =
    pure unitValue := by kernel_rfl

/-- A transcript of `overLoop` at two rounds: the heard sequence and the rounds' coins. -/
def overRounds (first second drawn drawnAgain : Bool) : Val I.carrier :=
  .tuple [.sequence #[.bool first, .bool second],
    .sequence #[.tuple [.bool drawn], .tuple [.bool drawnAgain]]]

-- A loop over a heard sequence, with a told check on the round's item.
example : decided overLoopLinked [2] unitValue (overRounds true false true false) =
    pure unitValue := by kernel_rfl
example : accepted overLoopLinked [2] unitValue (overRounds true false true false) =
    pure unitValue := by kernel_rfl
example : decided overLoopLinked [2] unitValue (overRounds true false true true) = failure := by
  kernel_rfl
example : accepted overLoopLinked [2] unitValue (overRounds true false true true) =
    failure := by kernel_rfl
example : decided overLoopLinked [2] unitValue (.tuple [.sequence #[.bool true],
    .sequence #[.tuple [.bool true], .tuple [.bool true]]]) = failure := by kernel_rfl
example : accepted overLoopLinked [2] unitValue (.tuple [.sequence #[.bool true],
    .sequence #[.tuple [.bool true], .tuple [.bool true]]]) = failure := by kernel_rfl

-- A branch that yields a public value, which a told check reads after it.
example : decided yieldingBranchLinked [] unitValue (.tuple [.bool false, .inject 0 (.tuple [])]) =
    pure unitValue := by kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool false, .inject 0 (.tuple [])]) = pure unitValue := by kernel_rfl
example : decided yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool true])]) = pure unitValue := by
  kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool true])]) = pure unitValue := by
  kernel_rfl
example : decided yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool false])]) = failure := by kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool false])]) = failure := by kernel_rfl
example : decided yieldingBranchLinked [] unitValue (.tuple [.bool true, .inject 1 (.tuple [])]) =
    failure := by kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [])]) = failure := by kernel_rfl

-- A branch on a natural beyond the arms takes the last.
example : decided (alone naturalBranch) [] unitValue
    (.tuple [.nat 5, .inject 1 (.tuple [.bool true])]) = pure unitValue := by kernel_rfl
example : accepted (alone naturalBranch) [] unitValue
    (.tuple [.nat 5, .inject 1 (.tuple [.bool true])]) = pure unitValue := by kernel_rfl
example : decided (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 0 (.tuple [])]) =
    failure := by kernel_rfl
example : accepted (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 0 (.tuple [])]) =
    failure := by kernel_rfl
example : decided (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 1 (.tuple [])]) =
    failure := by kernel_rfl
example : accepted (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 1 (.tuple [])]) =
    failure := by kernel_rfl

-- A call of a child at a natural of its own and one of its instance, whose output a told
-- check reads.
example : decided countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true], .tuple [.bool false]]]]) =
    pure unitValue := by kernel_rfl
example : accepted countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true], .tuple [.bool false]]]]) =
    pure unitValue := by kernel_rfl
example : decided countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true]]]]) = failure := by kernel_rfl
example : accepted countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true]]]]) = failure := by kernel_rfl

-- The two agree outside the class as well: a step of the verifier's own, and a branch on a
-- value that all compute. The decision is the view of no role, which every typed description
-- has.
example : decided (alone ownStep) [] unitValue (.tuple [.bool true, .bool false]) =
    pure unitValue := by kernel_rfl
example : accepted (alone ownStep) [] unitValue (.tuple [.bool true, .bool false]) =
    pure unitValue := by kernel_rfl
example : decided (alone computedBranch) [] unitValue (.tuple [.inject 0 (.tuple [])]) =
    failure := by kernel_rfl
example : accepted (alone computedBranch) [] unitValue (.tuple [.inject 0 (.tuple [])]) =
    failure := by kernel_rfl

-- A control: at other than the naturals of the description, the decision's code faults and so
-- does the fold: at a natural more, at a description of none and at one of one natural, and at
-- a natural fewer.
example : decided challengeLinked [5] unitValue (.tuple [.bool true, .bool false, .bool false]) =
    failure := by kernel_rfl
example : accepted challengeLinked [5] unitValue (.tuple [.bool true, .bool false, .bool false]) =
    failure := by kernel_rfl
example : decided echoLinked [2, 7] (.bool false) (twoRounds true true false false) =
    failure := by kernel_rfl
example : accepted echoLinked [2, 7] (.bool false) (twoRounds true true false false) =
    failure := by kernel_rfl
example : decided echoLinked [] (.bool false) (twoRounds true true false false) =
    failure := by kernel_rfl
example : accepted echoLinked [] (.bool false) (twoRounds true true false false) =
    failure := by kernel_rfl

-- The hypothesis of `decision_code` holds at the challenge, at a description with a loop, at one
-- with a call, at one whose loop carries a value and at one whose branch yields a value:
-- projection gives each a decision that is checked code.
example : (challengeLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (echoLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (sharedCallLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (carriedLoopLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (yieldingBranchLinked.program? vocabulary .decide).isSome = true := by decide +kernel

-- So the theorem applies there, at every claim and every transcript, and says what the
-- examples above check: at the naturals of the description,
example (claim transcript : Val I.carrier) :
    decidingOf I (meaning I ((challengeLinked.program? vocabulary .decide).get
        (by decide +kernel)) [] [claim, transcript]) =
      decidingOf I (linkedDecision I challengeLinked [] claim transcript) :=
  decision_code (Option.some_get _).symm claim transcript
example (count : Nat) (claim transcript : Val I.carrier) :
    decidingOf I (meaning I ((echoLinked.program? vocabulary .decide).get
        (by decide +kernel)) [count] [claim, transcript]) =
      decidingOf I (linkedDecision I echoLinked [count] claim transcript) :=
  decision_code (Option.some_get _).symm claim transcript
example (claim transcript : Val I.carrier) :
    decidingOf I (meaning I ((sharedCallLinked.program? vocabulary .decide).get
        (by decide +kernel)) [] [claim, transcript]) =
      decidingOf I (linkedDecision I sharedCallLinked [] claim transcript) :=
  decision_code (Option.some_get _).symm claim transcript
example (count : Nat) (claim transcript : Val I.carrier) :
    decidingOf I (meaning I ((carriedLoopLinked.program? vocabulary .decide).get
        (by decide +kernel)) [count] [claim, transcript]) =
      decidingOf I (linkedDecision I carriedLoopLinked [count] claim transcript) :=
  decision_code (Option.some_get _).symm claim transcript
example (claim transcript : Val I.carrier) :
    decidingOf I (meaning I ((yieldingBranchLinked.program? vocabulary .decide).get
        (by decide +kernel)) [] [claim, transcript]) =
      decidingOf I (linkedDecision I yieldingBranchLinked [] claim transcript) :=
  decision_code (Option.some_get _).symm claim transcript

-- and at a natural more, where both end with a fault.
example (claim transcript : Val I.carrier) :
    decidingOf I (meaning I ((challengeLinked.program? vocabulary .decide).get
        (by decide +kernel)) [5] [claim, transcript]) =
      decidingOf I (linkedDecision I challengeLinked [5] claim transcript) :=
  decision_code (Option.some_get _).symm claim transcript

-- The theorem rests on no hole.
/--
info: 'Demonstrandum.Source.decision_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Source.decision_code

/-! ## What the fold reaches -/

-- The interpreter and typing, which gives the view; no projection and no generated code.
/-- info: [Demonstrandum.Semantics.Spec.Eval, Quod.Description.Typing] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval Quod.Description.Project Quod.Description.Code
  Quod.Description.Typing from Demonstrandum.Source.linkedDecision

/-! ## The parts of the fold -/

example : decidingOf I (entryAt (I := I) (.tuple [.bool true]) 0) = pure (.bool true) := by
  kernel_rfl
example : decidingOf I (entryAt (I := I) (.tuple [.bool true]) 1) = failure := by kernel_rfl
example : decidingOf I (entryAt (I := I) (.bool true) 0) = failure := by kernel_rfl

example : decidingOf I (checked (I := I) (.bool true)) = pure () := by kernel_rfl
example : decidingOf I (checked (I := I) (.bool false)) = failure := by kernel_rfl
example : decidingOf I (checked (I := I) (.nat 0)) = failure := by kernel_rfl

end DemonstrandumTests.Source.Decides
