module

import QuodLibrary.Transport.Wrapper
import QuodLibraryTests.Transport.Programs
import Demonstrandum.Bridge.Line.Address
import Quod.Datum.Scheme
import Quod.Datum.Check.Code

/-! The root of a deployment of the wrapper: the purpose, and nothing of the code. Two purposes
give two roots. Two decisions at one purpose give one root and two verifiers, so what tells them
apart on the line is the tag: at one root, two tags give two cells. The sender starts from the
verifier's root. A private edit that declares nothing, here a prover with a private temporary at
two types, leaves the verifier equal. -/

namespace QuodLibraryTests.Transport.Entry

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibraryTests.Transport.Programs (heardType hearing decision claimDecision)

def hearingR : Resolved := .mk hearing 0 [] [] [] []

/-- The verifier of a decision, at a purpose. -/
def verifierOf (purpose : List UInt8) (verdict : Def) : Resolved :=
  lineEntry purpose 0 1 1 hearingR (.mk verdict 0 [] [] [] []) 0 [.bool, heardType, Core.unit] []

-- The verifier holds the purpose as its root; it is checked as code.
example : verifierOf [1] decision = lineInstance ⟨#[1]⟩ 0 1 1
    hearingR (.mk decision 0 [] [] [] []) 0 [.bool, heardType, Core.unit] [] := rfl
example : (verifierOf [1] decision).checked (vocabulary 1 1) = true := by decide +kernel

/-! ## Two purposes, two decisions, two tags -/

/-- The constant sequence of bytes that statements compute first. -/
def firstBytes : List Statement → Option (List UInt8)
  | .compute _ (.bytes value) :: _ => some value.data.toList
  | _ => none

/-- The root that a verifier starts its line with, in the arm of a proof that is chunks. -/
def rootIn (verifier : Resolved) : Option (List UInt8) :=
  match verifier.source.body with
  | .mk [_, .branch _ _ _ [_, .mk statements _]] _ => firstBytes statements
  | _ => none

/-- The root that a sender starts its line with. -/
def rootSent (sender : Resolved) : Option (List UInt8) :=
  match sender.source.body with
  | .mk statements _ => firstBytes statements

-- The root of a verifier is the purpose: of either decision, and no other at
-- another purpose.
example : rootIn (verifierOf [1, 2] decision) = some [1, 2] := by decide +kernel
example : rootIn (verifierOf [1, 2] claimDecision) = some [1, 2] := by decide +kernel
example : rootIn (verifierOf [3] decision) = some [3] := by decide +kernel

/-- How many statements the decision that fills the second slot of a verifier has. -/
def decisionLength : Resolved → Option Nat
  | .mk _ _ _ _ (_ :: (decided, _) :: _) _ =>
    match decided.source.body with
    | .mk statements _ => some statements.length
  | _ => none

-- The verifiers of the two decisions are two codes at that one root.
example : verifierOf [1, 2] decision ≠ verifierOf [1, 2] claimDecision := fun same =>
  absurd (congrArg decisionLength same) (by decide +kernel)

-- The cell of the first block at the one root differs where the tag does.
example : addressCell (lineRoot [1, 2]).data.toList (taggedInput [7] [] [1]) [] ≠
    addressCell (lineRoot [1, 2]).data.toList (taggedInput [8] [] [1]) [] := by decide +kernel

/-! ## The sender -/

/-- A speaking group's program that takes a claim and a witness and says nothing. -/
def silent : Resolved := .mk {
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, Core.unit], Core.unit, ⟨[], []⟩⟩
  body := .mk [.compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

-- The sender at a purpose has the same root.
example (signature : DescriptionSignature) :
    (lineProver [1, 2] 0 1 1 signature silent).bind rootSent = some [1, 2] := rfl

/-! ## A private edit -/

/-- A prover with a private temporary, at a type. -/
def proverAt (temporary : Ty) (value : Expression) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes, .bool, .tuple []], .bytes, ⟨[], []⟩⟩
  body := .mk [.compute temporary value, .compute .bytes (.bytes ByteArray.empty)] 0

/-- The type of the first statement of a body. -/
def temporaryOf (code : Def) : Ty :=
  match code.body with
  | .mk (.compute type _ :: _) _ => type
  | _ => Core.unit

/-- A scheme of the verifier and a prover. -/
def schemeOf (prover : Def) : Scheme Resolved :=
  ⟨verifierOf [1] decision, .mk prover 0 [] [] [] [], none, [], []⟩

-- The two provers are two codes, with the temporary at two types; both are checked.
example : (proverAt .bool (.boolean true)).check = .ok () := by decide +kernel
example : (proverAt .nat (.natural (.literal 0))).check = .ok () := by decide +kernel
example : proverAt .bool (.boolean true) ≠ proverAt .nat (.natural (.literal 0)) :=
  fun same => absurd (congrArg temporaryOf same) (by decide)

-- The verifier is equal.
example : (schemeOf (proverAt .bool (.boolean true))).verify =
    (schemeOf (proverAt .nat (.natural (.literal 0)))).verify := rfl

end QuodLibraryTests.Transport.Entry
