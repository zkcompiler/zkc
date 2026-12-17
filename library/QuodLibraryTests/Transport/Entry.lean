module

import QuodLibrary.Transport.Entry
import QuodLibraryTests.Transport.Programs
import Quod.Datum.Scheme
import Quod.Datum.Check.Code

/-! The root of a deployment of the wrapper: computed from what the wrapper links, with no
identity given to it. Its public semantics is the canonical bytes of the wrapper in hand with no
root, which are read back. Two purposes give two roots. A private edit that declares nothing,
here a prover with a private temporary at two types, leaves the verifier and so the root and
every cell equal. A changed decision changes the wrapper in hand with no root, and so the
root; so does a declaration added to the vocabulary of the decision, which no statement
uses. -/

namespace QuodLibraryTests.Transport.Entry

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibraryTests.Transport.Programs (heardType hearing decision claimDecision)

def hearingR : Resolved := .mk hearing 0 [] [] [] []

/-- The verifier of a decision, at a purpose. -/
def verifierOf (purpose : List UInt8) (verdict : Def) : Resolved :=
  lineEntry purpose 0 1 1 hearingR (.mk verdict 0 [] [] [] []) 0 [.bool, heardType, Core.unit] []

/-- The root of a decision, at a purpose. -/
def rootOf (purpose : List UInt8) (verdict : Def) : ByteArray :=
  lineRoot purpose 0 1 1 hearingR (.mk verdict 0 [] [] [] []) 0 [.bool, heardType, Core.unit] []

/-- The wrapper in hand of a decision with no root in it. -/
def unrooted (verdict : Def) : Resolved :=
  lineInstance ByteArray.empty 0 1 1 hearingR (.mk verdict 0 [] [] [] []) 0
    [.bool, heardType, Core.unit] []

-- The verifier embeds the root that it computes; it is checked as code.
example : verifierOf [1] decision = lineInstance (rootOf [1] decision) 0 1 1
    hearingR (.mk decision 0 [] [] [] []) 0 [.bool, heardType, Core.unit] [] := rfl
example : (verifierOf [1] decision).checked (vocabulary 1 1) = true := by decide +kernel

-- The root is the frames of the version, the canonical bytes of the wrapper in hand with no
-- root, the profile, the sizes, the setup and the purpose.
example : (rootOf [1] decision).data.toList =
    chunkFrames.write [[2], (unrooted decision).write, [0], [1, 1, 1, 1, 1, 0], [], [1]] := by
  decide +kernel
-- The public semantics is read back as the wrapper in hand with no root.
example : Bytes.readWhole Resolved.read (linePublic [1] 0 1 1 hearingR (.mk decision 0 [] [] [] [])
    0 [.bool, heardType, Core.unit] []).semantics = .ok (unrooted decision) :=
  Resolved.read_write.readWhole _

/-! ## Two purposes -/

example : rootOf [1] decision ≠ rootOf [2] decision :=
  lineRoot_purpose (by decide) 0 1 1 hearingR _ 0 _ []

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

-- The roots differ, with no assumption on the canonical bytes of code.
example : rootOf [1] decision ≠ rootOf [1] claimDecision :=
  lineRoot_decision [1] 0 1 1 hearingR decisions 0 _ []
-- The same, computed by the kernel: the two roots are two byte strings.
example : (rootOf [1] decision).data ≠ (rootOf [1] claimDecision).data := by decide +kernel

/-! ## A declaration that no statement uses -/

/-- The decision with one more declaration in its vocabulary, and the same statements. -/
def declaring : Def := { Programs.decision with vocabulary := ⟨[], [chunked], [], []⟩ }

example : declaring.body = decision.body := rfl
example : declaring.signature = decision.signature := rfl
example : declaring.check = .ok () := by decide +kernel

theorem declared : Resolved.mk decision 0 [] [] [] [] ≠ .mk declaring 0 [] [] [] [] :=
  fun same => absurd
    (congrArg (fun code : Def => code.vocabulary.functions.length) (Resolved.mk.inj same).1)
    (by decide)

-- The linked decision carries its vocabulary, so the root changes though no statement did.
example : rootOf [1] decision ≠ rootOf [1] declaring :=
  lineRoot_decision [1] 0 1 1 hearingR declared 0 _ []

end QuodLibraryTests.Transport.Entry
