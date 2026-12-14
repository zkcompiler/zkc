module

import Demonstrandum.Source.Supported
import Demonstrandum.Bridge.Transport
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach
import DemonstrandumTests.Support.Sources

/-! The class of descriptions that the hearing covers, on descriptions written by hand. Each
description of the class is typed jointly and heard by its public verifier; a step of the
verifier's own, a branch on a value that it does not hear, and a coin type that is bounded by
zero are each outside it. The class is decided by a recursion that reaches the joint typing
and no projection. On the class the hearing is settled, here over values, over chunks and over
any reader; outside it, it is not. -/

namespace DemonstrandumTests.Source.Supported

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

/-- The interpretation of the tests. -/
abbrev I := interpretation

/-! ## The class -/

example : Supported vocabulary challengeLinked := by decide +kernel
example : Supported vocabulary (alone branches) := by decide +kernel
example : Supported vocabulary (alone twoCoins) := by decide +kernel
example : Supported vocabulary (alone rounds) := by decide +kernel
example : Supported vocabulary echoLinked := by decide +kernel
example : Supported vocabulary (alone onClaim) := by decide +kernel
example : Supported vocabulary (alone stopping) := by decide +kernel
example : Supported vocabulary sharedCallLinked := by decide +kernel
example : Supported vocabulary carriedLoopLinked := by decide +kernel
example : Supported vocabulary overLoopLinked := by decide +kernel
example : Supported vocabulary yieldingBranchLinked := by decide +kernel
example : Supported vocabulary (alone naturalBranch) := by decide +kernel
example : Supported vocabulary countedCallerLinked := by decide +kernel

-- Unlike: two roles of the verifier, and a call of a linked child.
example : Supported vocabulary (alone twoVerifiers) := by decide +kernel
example : Supported vocabulary callerLinked := by decide +kernel

-- A call with no child linked is typed but is no fit: outside the class.
example : ¬ Supported vocabulary (alone caller) := by decide +kernel

-- A step of the verifier's own: typed, and not heard.
example : typedTree vocabulary (alone ownStep) = true := by decide +kernel
example : hearable (alone ownStep) (verifiersOf (alone ownStep)) true = false := by decide +kernel
example : ¬ Supported vocabulary (alone ownStep) := by decide +kernel

-- A branch among everyone on a value that all compute: typed, and not heard.
example : typedTree vocabulary (alone computedBranch) = true := by decide +kernel
example : hearable (alone computedBranch) (verifiersOf (alone computedBranch)) true = false := by
  decide +kernel
example : ¬ Supported vocabulary (alone computedBranch) := by decide +kernel

-- A coin bounded by a natural that can be zero is refused by the typing, which admits a coin
-- type only where it is positive by form; heard, it would be no coin at zero.
example : hearable (alone (coinOf 1 (.bounded (.parameter 0))))
    (verifiersOf (alone (coinOf 1 (.bounded (.parameter 0))))) true = true := by decide +kernel
example : typedTree vocabulary (alone (coinOf 1 (.bounded (.parameter 0)))) = false := by
  decide +kernel
example : typedTree vocabulary (alone (coinOf 0 (.bounded (.literal 0)))) = false := by
  decide +kernel

-- The refusal is that of the coin's type as the static family of the coin operation, whose
-- class admits a bound with a positive literal term only.
example : ((coinOf 1 (.bounded (.parameter 0))).typed matches .error (.type "static family")) =
    true := by decide +kernel
example : ((coinOf 0 (.bounded (.literal 0))).typed matches .error (.type "static family")) =
    true := by decide +kernel
example :
    Supported vocabulary (alone (coinOf 1 (.bounded (Size.add (.parameter 0) (.literal 1))))) := by
  decide +kernel
example : Supported vocabulary (alone (coinOf 0 (.bounded (.literal 2)))) := by decide +kernel

-- The claim known or not: a branch on the claim is heard only where the claim is known.
example : hearable (alone onClaim) (verifiersOf (alone onClaim)) false = false := by
  decide +kernel

-- The joint check agrees with the check of a linked description, which also projects.
example : challengeLinked.checked vocabulary = true := by decide +kernel
example : (alone ownStep).checked vocabulary = true := by decide +kernel

/-! ## What the class reaches -/

-- Whether the walk hears a description reaches neither the interpreter, nor projection, nor
-- typing; the class reaches typing alone.
/-- info: [] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval Quod.Description.Project Quod.Description.Program
  Quod.Description.Decision Quod.Description.Typing Quod.Description.Check
  from Demonstrandum.Source.hearable

/-- info: [Quod.Description.Typing] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval Quod.Description.Project Quod.Description.Program
  Quod.Description.Decision Quod.Description.Typing Quod.Description.Check
  from Demonstrandum.Source.Supported

-- Controls: the check of a linked description and the projection reach projection, and the
-- meaning of code reaches the interpreter.
/-- info: [Quod.Description.Project, Quod.Description.Program, Quod.Description.Decision] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval Quod.Description.Project Quod.Description.Program
  Quod.Description.Decision from Quod.Datum.ResolvedDescription.program?

/-- info: [Quod.Description.Project, Quod.Description.Typing, Quod.Description.Check] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Typing Quod.Description.Check
  from Quod.Datum.ResolvedDescription.checked

/-- info: [Demonstrandum.Semantics.Spec.Eval] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval from Demonstrandum.meaning

/-! ## The ends of a hearing -/

/-- The hearing of the public verifier of a linked description, at a reader. -/
abbrev heard {Message : Type} (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) : SourceHearing I Message :=
  publicHearing I read root sizes claim

-- On the class, at every reader: the hearing of the challenge is settled. This is the owed
-- statement at the challenge, whose hypotheses hold.
example :
    Supported vocabulary challengeLinked ∧ ([] : List Nat).length = naturalsOf challengeLinked :=
  ⟨by decide +kernel, rfl⟩

theorem challenge_settled {Message : Type} (read : Reader I Message) :
    Settled (heard read challengeLinked [] (.tuple [])) := by
  intro first
  dsimp only
  split
  · intro coin second
    dsimp only
    split
    · rfl
    · trivial
  · trivial

example : Settled (heard (valueReader I) challengeLinked [] (.tuple [])) :=
  challenge_settled _

example : Settled (heard (chunkReader I 0) challengeLinked [] (.tuple [])) :=
  challenge_settled _

-- A branch on the claim, at either claim.
example (claim : Bool) : Settled (heard (valueReader I) (alone onClaim) [] (.bool claim)) := by
  cases claim
  · rfl
  · intro coin
    rfl

-- A claim not of the claim's type selects no arm: the end is outside the class.
example : ¬ Settled (heard (valueReader I) (alone onClaim) [] (.nat 0)) := Bool.false_ne_true

-- Outside the class: a step of the verifier's own ends the hearing with no transcript.
example : ¬ Settled (heard (valueReader I) (alone ownStep) [] (.tuple [])) :=
  fun settled => Bool.false_ne_true (settled (.bool true))

-- A coin type bounded by zero at the naturals is no coin: no transcript.
example : ¬ Settled (heard (valueReader I) (alone (coinOf 1 (.bounded (.parameter 0)))) [0]
    (.tuple [])) :=
  fun settled => Bool.false_ne_true (settled (.bool true))

-- `Settled` of hearings that are not of a description.
example : Settled (Message := Nat) (CoinType := Unit) (Coin := fun _ => Bool)
    (.coin () fun value => if value then .done (some 0) else .reject) := by
  intro value
  cases value
  · trivial
  · rfl

example : ¬ Settled (Message := Nat) (CoinType := Unit) (Coin := fun _ => Bool)
    (Transcript := Nat) (.hear fun message => if message = 0 then .done none else .reject) :=
  fun settled => Bool.false_ne_true (settled 0)

/-! ## The programs of a description of the class -/

-- On the class every group projects, here at every subset of the roles and some repeated,
-- and so does the decision: the conclusion of the owed coverage at instances.
example : [[], [0], [1], [0, 1], [1, 0], [0, 0]].all
    (fun group => (challengeLinked.program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : (challengeLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : [[], [0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]].all
    (fun group => ((alone twoVerifiers).program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : [[], [0], [1], [0, 1]].all
    (fun group => (callerLinked.program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : (echoLinked.program? vocabulary .decide).isSome = true := by decide +kernel

-- Projection is not the class: a description outside it projects as well.
example : ((alone ownStep).program? vocabulary (.live [1])).isSome = true := by decide +kernel

-- A group with a role that the description has not is refused.
example : (challengeLinked.program? vocabulary (.live [2])).isSome = false := by decide +kernel

end DemonstrandumTests.Source.Supported
