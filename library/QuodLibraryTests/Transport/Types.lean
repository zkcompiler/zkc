module

import Demonstrandum.Semantics.Types.Size
import QuodLibrary.Transport.Types
import QuodLibraryTests.Transport.Opening.Run

/-!
# What the programs of the line take and give, at a stage of the tests

The line makes a verifier and a prover of the programs of the stage, with nothing committed to and
with the tree as the commitment to its kind (`made`). The types of the four are had from the two
theorems, with no program computed. The claim is as many naturals as the static one says, and each
program takes that many, whatever their number is (`verifier_types`, `prover_types`). The witness is
the vector of three that the program that speaks takes: the signature of the stage says nothing of
it.

**A prover is made of a program that takes a claim and a witness.** Of the stage's hearer, which
takes a claim alone, the line makes none (`no_prover`).
-/

namespace QuodLibraryTests.Transport.Types

open Quod.Datum Demonstrandum QuodLibrary.Transport QuodLibraryTests.Transport.Opening
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt transcriptAt
  vectorAt)

/-- The type of a claim of as many naturals as the static one says. -/
def claim : Ty := .sequence .nat (.parameter 0)

theorem claim_eval (count : Nat) :
    claim.eval [count] [] [] = .sequence count fun _ => .nat := by
  rw [claim, Ty.eval, Size.eval_parameter]
  rfl

theorem vector_eval (count : Nat) :
    (vectorAt 3).eval [count] [] [] = .sequence 3 fun _ => .nat := by
  rw [vectorAt, Ty.eval, Size.eval_literal]
  rfl

/-- The signature of the stage, with that claim. -/
def signature : DescriptionSignature where
  naturals := 1
  roles := []
  claim := claim
  output := Core.unit
  transcript := transcriptAt 3
  decisionInterface := ⟨[.ofKind (key% "vector") .query], []⟩

/-- The verifier that the line makes of the stage at some uses. -/
def verifier (uses : List CommittingUse) : Option Resolved :=
  wrapped 1 1 (jointAt 3) (checkedUses uses) [7] 0
    (.ofStage signature (hearerAt 3) (decisionAt 3 2))

/-- The prover that the line makes at some uses of a program that speaks. -/
def prover (uses : List CommittingUse) (speaker : Resolved := speakerAt 3) : Option Resolved :=
  wrappedProver 1 1 (jointAt 3) uses [7] 0 signature (decisionAt 3 2) speaker

/-- **The line makes both**, with no commitment and with the tree. -/
theorem made : [[], Run.committed].map (fun uses =>
    ((verifier uses).isSome, (prover uses).isSome)) = [(true, true), (true, true)] := by
  decide +kernel

variable {uses : List CommittingUse} {code : Resolved}

/-- **What the verifier takes and gives**, at every number of naturals in the claim. -/
theorem verifier_types (is : verifier uses = some code) (count : Nat) :
    parametersAt code [count] = [.bytes, .sequence count fun _ => .nat, .bytes] ∧
      code.signature.result.eval [count] [] [] = .tuple [] := by
  rw [← claim_eval]
  exact (types_of_wraps is [count]).2

/-- **What the prover takes and gives**, at every number of naturals in the claim. -/
theorem prover_types (is : prover uses = some code) (count : Nat) :
    parametersAt code [count] =
        [.bytes, .sequence count fun _ => .nat, .sequence 3 fun _ => .nat] ∧
      code.signature.result.eval [count] [] [] = .bytes := by
  obtain ⟨-, _, _, two, takes, gives⟩ := types_of_proves is [count]
  cases two
  rw [show Ty.atInstance 0 [] (vectorAt 3) = vectorAt 3 by decide +kernel, vector_eval] at takes
  rw [← claim_eval]
  exact ⟨takes, gives⟩

/-- **Of a program that takes a claim alone no prover is made.** -/
theorem no_prover : [[], Run.committed].map (prover · (hearerAt 3)) = [none, none] := by
  decide +kernel

end QuodLibraryTests.Transport.Types
