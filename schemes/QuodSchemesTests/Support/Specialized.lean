module

public import QuodLibraryTests.Transport.Opening.Finite
public import Quod.Codec.Resolved
public import DemonstrandumTests.Support.KernelRfl

/-! Deployments of the one-stage schemes of the finite stage. The deployment `specialized` at a use
makes `verify` at the use the verifier where the context is empty and the hearing and the decision
are written as those of `usingTree` (`recognizes`), and makes no prover. At the deployment of its
use (`overTree`, `overClear`) each scheme has `verify` at the use as its generated verifier
(`programsTree`, `programsClear`) and is admitted (`admitsTree`, `admitsClear`), and the hearer with
the decision that asks once is not recognized (`other_program`). -/

@[expose] public section

namespace QuodSchemesTests.Specialized

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises (claim witness)
open QuodLibraryTests.Commitment.Premises.Finite

/-- Whether a hearing and a decision are written as a hearer and a decision of `usingTree`. -/
def recognizes (hearing decision : Resolved) : Bool :=
  ((usingTree.hearer (jointAt 3)).any fun h => h.write == hearing.write) &&
    ((usingTree.decision (jointAt 3)).any fun d => d.write == decision.write)

/-- The deployment at a use: its verifier is `verify` at the use where the context is empty and
`recognizes` holds of the hearing and the decision, and none otherwise; it has no prover; a block
has at most one coin, of the type of positions below three; and it commits to the stage's kind. -/
def specialized (u : Use) : Deployment where
  verifier context programs :=
    if context.isEmpty && recognizes programs.hearer programs.decision then some (verify u)
    else none
  prover _ _ _ _ := none
  capacity := some 1
  decodes _ type := type.same (.bounded 3)
  kinds := [Run.kind.key]

/-- The deployment at the use of the tree. -/
def overTree : Deployment := specialized tree
/-- The deployment at the use of the payload in the clear. -/
def overClear : Deployment := specialized clear

/-- At `overTree`, `verify` at `tree` is the generated verifier of `usingTree`, with the claim, the
bytes of a proof and the witness as the types of the games. -/
theorem programsTree :
    usingTree.GeneratedVerifier (jointAt 3) overTree (verify tree) ⟨claim, .bytes, witness⟩ :=
  ⟨rfl, by kernel_rfl, by kernel_rfl⟩

/-- At `overClear`, `verify` at `clear` is the generated verifier of `usingClear`, with the claim,
the bytes of a proof and the witness as the types of the games. -/
theorem programsClear :
    usingClear.GeneratedVerifier (jointAt 3) overClear (verify clear) ⟨claim, .bytes, witness⟩ :=
  ⟨rfl, by kernel_rfl, by kernel_rfl⟩

/-- **The scheme at the tree is admitted** at `overTree`. -/
theorem admitsTree : usingTree.admitted (jointAt 3) overTree = true := by decide +kernel
/-- **The scheme at the payload in the clear is admitted** at `overClear`. -/
theorem admitsClear : usingClear.admitted (jointAt 3) overClear = true := by decide +kernel

/-- `recognizes` does not hold of the hearer at three with the decision that asks once. -/
theorem other_program :
    recognizes (hearerAt 3) (decisionAt 3 1) = false := by decide +kernel

end QuodSchemesTests.Specialized

end
