module

public import QuodLibraryTests.Transport.Opening.Finite
public import Quod.Codec.Resolved
public import DemonstrandumTests.Support.KernelRfl

/-! A registry of deployments for the one-stage schemes of the finite stage. The reader
`specialized` of a deployment reads that deployment alone, gives `verify` at its use as the
verifier where the context is empty and the hearing and the decision are written as those of
`usingTree` (`recognizes`), and has no prover. At the registry of the two readers (`registry`),
each scheme has `verify` at its use as its generated verifier (`programsTree`, `programsClear`)
and is admitted (`admitsTree`, `admitsClear`), and the hearer with the decision that asks once is
not recognized (`other_program`). -/

@[expose] public section

namespace QuodSchemesTests.Registry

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

/-- The reader of a deployment `d` at a use: it reads `d` alone; its verifier is `verify` at the use
where the context is empty and `recognizes` holds of the hearing and the decision, and none
otherwise; it has no prover; it decodes the coins of the type of positions below three; and it
serves the kind written as the stage's kind. -/
def specialized (d : Deployment) (u : Use) : DeploymentReader where
  reads := (· == d)
  verifier := fun _ _ context _ hearing decision =>
    if context.isEmpty && recognizes hearing decision then some (verify u) else none
  prover := fun _ _ _ _ _ _ => none
  decodes := fun _ _ t => t.same (.bounded 3)
  serves := fun _ kind => kind.write == Run.kind.write

/-- The registry with the readers `specialized` at `withTree` and `tree` and at `withClear` and
`clear`. -/
def registry : Deployments :=
  .ofReaders [specialized withTree tree, specialized withClear clear]

/-- At `registry`, `verify` at `tree` is the generated verifier of `usingTree`, with the claim, the
bytes of a proof and the witness as the types of the games. -/
theorem programsTree :
    usingTree.GeneratedVerifier (jointAt 3) registry (verify tree) ⟨claim, .bytes, witness⟩ :=
  ⟨rfl, by kernel_rfl, by kernel_rfl⟩

/-- At `registry`, `verify` at `clear` is the generated verifier of `usingClear`, with the claim,
the bytes of a proof and the witness as the types of the games. -/
theorem programsClear :
    usingClear.GeneratedVerifier (jointAt 3) registry (verify clear) ⟨claim, .bytes, witness⟩ :=
  ⟨rfl, by kernel_rfl, by kernel_rfl⟩

/-- **The scheme at the tree is admitted** at `registry`. -/
theorem admitsTree : usingTree.admitted (jointAt 3) registry = true := by decide +kernel
/-- **The scheme at the payload in the clear is admitted** at `registry`. -/
theorem admitsClear : usingClear.admitted (jointAt 3) registry = true := by decide +kernel

/-- `recognizes` does not hold of the hearer at three with the decision that asks once. -/
theorem other_program :
    recognizes (hearerAt 3) (decisionAt 3 1) = false := by decide +kernel

end QuodSchemesTests.Registry

end
