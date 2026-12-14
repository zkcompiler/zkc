module

import Demonstrandum.Source.Ties
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach
import DemonstrandumTests.Support.Sources

/-! The class of descriptions that the hearing covers, on descriptions written by hand. A
description of the class is typed jointly and its public verifier has a hearer: the view of its
verifier erases. The erasure refuses a step of the verifier's own, a branch on a value that the
hearer does not hold, and a call at a claim that the hearer does not hold of a child whose hearer
reads its claim; typing refuses a call whose roles are not played as the child's, and a coin
type that is not positive by form. The class is decided by typing and the erasure, with no
projection. -/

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

/-! ## Refused by the erasure -/

-- A step of the verifier's own: typed, and no hearer.
example : typedTree vocabulary (alone ownStep) = true := by decide +kernel
example : ownStep.hearer = .error (.role "a step of the verifier's own") := by kernel_rfl
example : ¬ Supported vocabulary (alone ownStep) := by decide +kernel

-- A branch among everyone on a value that all compute: typed, and no hearer.
example : typedTree vocabulary (alone computedBranch) = true := by decide +kernel
example : computedBranch.hearer =
    .error (.role "a branch on a value that the hearer does not hold") := by kernel_rfl
example : ¬ Supported vocabulary (alone computedBranch) := by decide +kernel

/-- A call of a child at a claim that all compute, of a type and a value, which the hearer does
not hold. -/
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

-- A child whose hearer reads its claim, called at a claim that the hearer does not hold: typed,
-- the call does not give the claim, and the child is not heard without it.
example : onClaim.hearer.map Hears.readsClaim = .ok true := by kernel_rfl
example : (computedClaimCaller onClaim .bool (.boolean true)).hearer.map Hears.calls =
    .ok [(0, false)] := by kernel_rfl
example : typedTree vocabulary (computedClaimLinked onClaim .bool (.boolean true)) = true := by
  decide +kernel
example : ¬ Supported vocabulary (computedClaimLinked onClaim .bool (.boolean true)) := by
  decide +kernel
-- Projection refuses the same: the child's hearer is asked without its claim.
example : ((computedClaimLinked onClaim .bool (.boolean true)).program? vocabulary
    (.hear true)).isNone = true := by decide +kernel
example : (Request.hear false).generate onClaim = .error .readsClaim := by kernel_rfl

-- A control: a child whose hearer does not read its claim is in the class at a computed claim,
-- and projection gives its caller's hearer.
example : child.hearer.map Hears.readsClaim = .ok false := by kernel_rfl
example : Supported vocabulary (computedClaimLinked child unit (.tuple [])) := by decide +kernel
example : ((computedClaimLinked child unit (.tuple [])).program? vocabulary
    (.hear true)).isSome = true := by decide +kernel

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
-- and so do the decision and the hearer: the conclusion of the owed coverage at instances.
example : [[], [0], [1], [0, 1], [1, 0], [0, 0]].all
    (fun group => (challengeLinked.program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : (challengeLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (challengeLinked.program? vocabulary (.hear true)).isSome = true := by decide +kernel
example : [[], [0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]].all
    (fun group => ((alone twoVerifiers).program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : [[], [0], [1], [0, 1]].all
    (fun group => (callerLinked.program? vocabulary (.live group)).isSome) = true := by
  decide +kernel
example : (callerLinked.program? vocabulary (.hear true)).isSome = true := by decide +kernel
example : (echoLinked.program? vocabulary .decide).isSome = true := by decide +kernel
example : (countedCallerLinked.program? vocabulary (.hear true)).isSome = true := by
  decide +kernel

-- The owed coverage applies at the challenge, which is in the class.
example : (challengeLinked.program? vocabulary (.hear true)).isSome = true :=
  (coverage (v := vocabulary) (by decide +kernel)).2.2

-- A control: a group with a role that the description does not have projects to nothing, which
-- the owed coverage excludes by its hypothesis on the group.
example : (challengeLinked.program? vocabulary (.live [7])).isNone = true := by decide +kernel

/-! ## What the class reaches -/

-- Typing and the erasure, and no projection.
/-- info: [Quod.Description.Typing, Quod.Description.Hears] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Typing Quod.Description.Hears
  from Demonstrandum.Source.Supported Demonstrandum.Source.hearable

-- A control: the projection reaches the code of each view.
/-- info: [Quod.Description.Project, Quod.Description.Code] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Code
  from Quod.Datum.ResolvedDescription.program?

end DemonstrandumTests.Source.Supported
