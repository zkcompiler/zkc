module

import Demonstrandum.Source.Ties
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach
import DemonstrandumTests.Support.Sources

/-! The class of descriptions that the hearing covers, on descriptions written by hand. A
description of the class is typed jointly and its public verifiers only hear, and those of every
description that it links. A group that only hears has no step of its own and plays, in a call,
exactly the child's verifier; it computes in public as every group does, so a branch on a value
that all compute and a call at a claim that all compute are of the class. Typing refuses a call
whose roles are not played as the child's, and a coin type that is not positive by form. The
class is decided by typing and the test of only hearing, with no projection. -/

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

/-! ## The class from the check -/

-- A checked description whose verifiers only hear is in the class, by the theorem.
example : Supported vocabulary challengeLinked :=
  .of_checked (by decide +kernel) (by decide +kernel)
example : Supported vocabulary callerLinked :=
  .of_checked (by decide +kernel) (by decide +kernel)

-- Each premise by itself is not enough. A checked description whose verifier has a step of its
-- own is outside the class; so is one whose verifiers only hear and that is not checked.
example : (alone ownStep).checked vocabulary = true := by decide +kernel
example : ¬ Supported vocabulary (alone ownStep) := by decide +kernel
example : (alone caller).passive = true := by decide +kernel
example : (alone caller).checked vocabulary = false := by decide +kernel

/-! ## Verifiers that do not only hear -/

-- A step of the verifier's own: typed, and the verifier does not only hear, so no hearer.
example : typedTree vocabulary (alone ownStep) = true := by decide +kernel
example : ownStep.passive = .error (.role "a step of the verifier's own") := by kernel_rfl
example : ¬ Supported vocabulary (alone ownStep) := by decide +kernel
example : ((alone ownStep).hearer? vocabulary).isNone = true := by decide +kernel

/-- A description that another calls, whose verifier computes a value of its own. -/
def ownChild : Description :=
  described [prover, verifier] unit (.tuple [unit, .bool])
    [.send 0 unit 2, .own 1 (.compute unit (.tuple [])), .coin 1 .bool,
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- `caller` linked with `ownChild`, whose signature is `child`'s. -/
def ownChildLinked : ResolvedDescription :=
  .mk caller 0 [] [] [] [] [(alone ownChild, [])]

-- A caller whose verifier only hears, over a child whose verifier does not: the caller's own
-- test passes and the tree is typed, and the whole is outside the class, with no hearer.
example : ownChild.signature = child.signature := rfl
example : caller.passive = .ok () := by kernel_rfl
example : typedTree vocabulary ownChildLinked = true := by decide +kernel
example : ownChildLinked.passive = false := by decide +kernel
example : ¬ Supported vocabulary ownChildLinked := by decide +kernel
example : (ownChildLinked.hearer? vocabulary).isNone = true := by decide +kernel

-- A control: the same caller over a child whose verifier only hears.
example : callerLinked.passive = true := by decide +kernel
example : (callerLinked.hearer? vocabulary).isSome = true := by decide +kernel

/-! ## Public computations of the verifiers -/

-- A branch among everyone on a value that all compute: the verifiers compute it as they
-- hear, so the description is of the class and has a hearer.
example : Supported vocabulary (alone computedBranch) := by decide +kernel
example : ((alone computedBranch).hearer? vocabulary).isSome = true := by decide +kernel

-- A computation of all roles that stops is of the class too: the hearing rejects where the
-- run reaches it.
example : Supported vocabulary (alone stopping) := by decide +kernel
example : ((alone stopping).hearer? vocabulary).isSome = true := by decide +kernel

/-- A call of a child at a claim that all compute, of a type and a value. -/
def computedClaimCaller (callee : Description) (claimType : Ty) (claimValue : Expression) :
    Description :=
  described [prover, verifier] unit (.tuple [callee.signature.transcript])
    [.shared (.compute claimType claimValue),
      .invoke 0 [] [0, 1] 0 [2, 1] unit [unit, unit] callee.signature.transcript] [2, 1, 0]
    (protocols := [callee.signature])

/-- `computedClaimCaller` linked with its child. -/
def computedClaimLinked (callee : Description) (claimType : Ty) (claimValue : Expression) :
    ResolvedDescription :=
  .mk (computedClaimCaller callee claimType claimValue) 0 [] [] [] [] [(alone callee, [])]

-- A child that branches on its claim, called at a claim that all compute: of the class, with
-- a hearer, as is a call of a child that does not read its claim.
example : Supported vocabulary (computedClaimLinked onClaim .bool (.boolean true)) := by
  decide +kernel
example : ((computedClaimLinked onClaim .bool (.boolean true)).hearer? vocabulary).isSome =
    true := by decide +kernel
example : Supported vocabulary (computedClaimLinked child unit (.tuple [])) := by decide +kernel
example : ((computedClaimLinked child unit (.tuple [])).hearer? vocabulary).isSome = true := by
  decide +kernel

/-! ## Refused by typing -/

/-- A call of `child` with its roles played the other way round: the verifier plays the child's
prover. -/
def swappedCaller : Description :=
  described [prover, verifier] unit (.tuple [.tuple [unit, .bool]])
    [.invoke 0 [] [1, 0] 2 [0, 1] unit [unit, unit] (.tuple [unit, .bool])] [2, 0, 1]
    (protocols := [child.signature])

-- The route after the call would not be the verifier's: typing refuses it.
example : swappedCaller.typed = .error (.role "interface") := by kernel_rfl
example : ¬ Supported vocabulary (.mk swappedCaller 0 [] [] [] [] [(alone child, [])]) := by
  decide +kernel

-- A coin bounded by a natural that can be zero is refused by the typing, which admits a coin
-- type only where it is positive by form.
example : ¬ Supported vocabulary (alone (coinOf 1 (.bounded (.parameter 0)))) := by
  decide +kernel

/-! ## The programs of a description of the class -/

-- On the class every group projects, here at every subset of the roles and some repeated,
-- and so do the decision and the hearer. That it is so at every description of the class is
-- owed and not stated.
example : [[], [0], [1], [0, 1], [1, 0], [0, 0]].all
    (fun group => (challengeLinked.program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : (challengeLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (challengeLinked.hearer? vocabulary).isSome = true := by decide +kernel
example : [[], [0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]].all
    (fun group => ((alone twoVerifiers).program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : [[], [0], [1], [0, 1]].all
    (fun group => (callerLinked.program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : ((alone twoVerifiers).hearer? vocabulary).isSome = true := by decide +kernel
example : (echoLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (countedCallerLinked.hearer? vocabulary).isSome = true := by decide +kernel

-- A control: a group with a role that the description does not have projects to nothing.
example : (challengeLinked.program? vocabulary (.live [7])).isNone = true := by decide +kernel

/-! ## What the class reaches -/

-- Typing and the test of only hearing, and no projection.
/-- info: [Quod.Description.Typing, Quod.Description.Hearer] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Typing Quod.Description.Hearer
  from Demonstrandum.Source.Supported

-- A control: the projection reaches the code of each view.
/-- info: [Quod.Description.Project, Quod.Description.Code] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Code
  from Quod.Datum.ResolvedDescription.program?

end DemonstrandumTests.Source.Supported
