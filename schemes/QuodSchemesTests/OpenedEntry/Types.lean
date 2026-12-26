module

import QuodLibrary.Transport.Opening.Header
import QuodSchemesTests.OpenedEntry.Programs
import QuodSchemesTests.Support.PrivateCode

/-!
# The opened entry with a value of a type that its commitment does not mention

The opened entry is over the line with a commitment. Here its vocabulary declares a primitive type
more, which neither the kind of the protocol nor the unit of the commitment mentions, and a value of
the type stands in the claim (`claiming`) or in the witness of the prover (`witnessing`). Both
schemes are admitted, and the verifier and the prover of each are checked code.

The code that reads the setups takes the claim, and stands under the header of the wrapper, so that
header declares the type (`QuodLibrary.Transport.verifierMentions`). The control is the verifier
with a header that is chosen without what stands under it: the type is not declared, and the
verifier is no checked code. No item under the header of the verifier takes the witness, and the
verifier of that scheme is the published one.
-/

namespace QuodSchemesTests.OpenedEntry.Types

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open QuodLibrary.Transport (committedVerifierIn plainSetups wrapperVocabulary)
open QuodSchemes.OpenedEntry.Generated (uses)

/-- The vocabulary of the opened entry with the type. -/
def wider : Vocabulary := noted vocabulary

/-- A value with one of the type. -/
def withNote (type : Ty) : Ty := .tuple [type, .primitive noteType.key]

/-- The opened entry with another claim and another witness. The steps are those of the opened entry
after one that takes a value from the claim or the witness; `sent` and `claimed` are the positions
of the vector and of the Boolean after that step. -/
def opened (claim witness : Ty) (first : Step) (sent claimed : Nat) (relates : Body) :
    CheckedScheme :=
  { scheme with
    stages := [.mk { Opening.description with
      vocabulary := { opened_entry.vocabulary with types := [noteType] }
      signature := { Opening.description.signature with
        claim
        roles := match Opening.description.signature.roles with
          | [prover, verifier] => [{ prover with witness }, verifier]
          | roles => roles }
      body := .mk [first,
        .sendOracle 0 entries.key ⟨[], []⟩ sent,
        .coin 1 position, .coin 1 position, .coin 1 target,
        .tell 0 [] [3, 2, 1, 0, claimed + 4],
        .shared (.compute unit (.tuple []))] [0, 0, 0] }
      0 [] [] [(accepts.linked, [])] [] []]
    relation := .mk {
      vocabulary := ⟨[noteType], [], [], []⟩
      families := []
      interfaces := []
      slots := []
      packages := []
      signature := ⟨0, [claim, witness], .bool, ⟨[], []⟩⟩
      body := relates } 0 [] [] [] [] }

/-- The opened entry whose claim is the Boolean and a value of the type. -/
def claiming : CheckedScheme :=
  opened (withNote .bool) vector (.shared (.compute .bool (.project 2 0))) 2 0
    (.mk [.compute .bool (.project 1 0)] 0)

/-- The opened entry whose prover knows the vector and a value of the type. -/
def witnessing : CheckedScheme :=
  opened .bool (withNote vector) (.own 0 (.compute vector (.project 1 0))) 0 3 (.mk [] 1)

/-- Whether a scheme is admitted with a verifier and a prover that are checked code. -/
def accepted (mine : CheckedScheme) : Bool :=
  mine.admitted wider assembly.deployments &&
    [mine.verifier wider assembly.deployments, mine.prover wider assembly.deployments].all
      (·.any (·.checked wider))

theorem claimed : accepted claiming = true := by decide +kernel

theorem witnessed : accepted witnessing = true ∧
    OfProver witnessing wider assembly.deployments Programs.verifier Programs.prover := by
  decide +kernel

/-! ## The header -/

/-- The verifier of the scheme with the wider claim, with a vocabulary in the header of its
wrapper. -/
def under (chosen : Vocabulary) : Option Resolved := do
  let stage ← claiming.claimStage
  let signature := stage.source.signature
  return committedVerifierIn chosen uses purpose 0 1 3 signature (← claiming.hearer wider)
    (← claiming.decision wider) (← plainSetups signature.naturals signature.claim uses)

/-- Whether the verifier with that header is checked code. -/
def passes (chosen : Vocabulary) : Bool := (under chosen).any (·.checked wider)

-- It is with the whole vocabulary, and not with a header chosen without what stands under it: that
-- one is the header of the opened entry.
example : passes wider = true := by decide +kernel
example : wrapperVocabulary wider 1 3 uses [] = vocabulary ∧ passes vocabulary = false := by
  decide +kernel

end QuodSchemesTests.OpenedEntry.Types
