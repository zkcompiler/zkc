module

import QuodLibrary.Transport.Entry
import QuodLibraryTests.Transport.Programs
import Quod.Datum.Scheme
import Quod.Datum.Check.Code

/-! The root of a deployment of the wrapper: computed from what the wrapper links, with no
identity given to it. Two purposes give two roots. A private edit, here a prover with a private
temporary at two types, leaves the verifier and so the cell equal. A changed decision changes the
wrapper in hand with no root, and so the root under canonical bytes of code that are injective;
the control: under bytes of code that do not tell code apart, the roots are equal. -/

namespace QuodLibraryTests.Transport.Entry

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibraryTests.Transport.Programs (heardType hearing decision claimDecision)

def hearingR : Resolved := .mk hearing 0 [] [] [] []

/-- The verifier of a decision, under a writer of code and a purpose. -/
def verifierOf (writer : Resolved → List UInt8) (purpose : List UInt8) (verdict : Def) :
    Resolved :=
  lineEntry writer purpose 0 1 1 hearingR (.mk verdict 0 [] [] [] []) 0
    [.bool, heardType, Core.unit] []

/-- The root of a decision, under a writer of code and a purpose. -/
def rootOf (writer : Resolved → List UInt8) (purpose : List UInt8) (verdict : Def) : ByteArray :=
  lineRoot writer purpose 0 1 1 hearingR (.mk verdict 0 [] [] [] []) 0
    [.bool, heardType, Core.unit] []

/-- A writer of code that writes every code alike. -/
def constant : Resolved → List UInt8 := fun _ => [0]

-- The verifier embeds the root that it computes; it is checked as code.
example : verifierOf constant [1] decision = lineInstance (rootOf constant [1] decision) 0 1 1
    hearingR (.mk decision 0 [] [] [] []) 0 [.bool, heardType, Core.unit] [] := rfl
example : (verifierOf constant [1] decision).checked (vocabulary 1 1) = true := by decide +kernel

-- The root is the frames of the version, the code with no root, the profile, the sizes, the
-- setup and the purpose.
example : (rootOf constant [1] decision).data.toList =
    [1, 1, 1, 0, 1, 0, 6, 1, 1, 1, 1, 1, 0, 0, 1, 1] := by decide

/-! ## Two purposes -/

example : rootOf constant [1] decision ≠ rootOf constant [2] decision :=
  lineRoot_purpose constant (by decide) 0 1 1 hearingR _ 0 _ []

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
  ⟨verifierOf constant [1] decision, .mk prover 0 [] [] [] [], none, [], []⟩

-- The two provers are two codes, with the temporary at two types; both are checked.
example : (proverAt .bool (.boolean true)).check = .ok () := by decide +kernel
example : (proverAt .nat (.natural (.literal 0))).check = .ok () := by decide +kernel
example : proverAt .bool (.boolean true) ≠ proverAt .nat (.natural (.literal 0)) :=
  fun same => absurd (congrArg temporaryOf same) (by decide)

-- The verifier, and so its root and every cell, is equal.
example : (schemeOf (proverAt .bool (.boolean true))).verify =
    (schemeOf (proverAt .nat (.natural (.literal 0)))).verify := rfl

/-! ## A changed decision -/

/-- The number of statements of the body of a decision. -/
def statementCount (code : Def) : Nat :=
  match code.body with
  | .mk statements _ => statements.length

theorem decisions : Resolved.mk decision 0 [] [] [] [] ≠ .mk claimDecision 0 [] [] [] [] :=
  fun same => absurd (congrArg statementCount (Resolved.mk.inj same).1) (by decide)

-- Under canonical bytes of code that are injective, the roots differ.
example (writer : Resolved → List UInt8) (canonical : Function.Injective writer) :
    rootOf writer [1] decision ≠ rootOf writer [1] claimDecision :=
  lineRoot_decision canonical [1] 0 1 1 hearingR decisions 0 _ []

-- The control: bytes of code that do not tell code apart give one root to both.
example : rootOf constant [1] decision = rootOf constant [1] claimDecision := rfl

end QuodLibraryTests.Transport.Entry
