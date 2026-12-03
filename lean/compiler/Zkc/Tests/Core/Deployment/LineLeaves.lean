import Zkc.Tests.Core.Deployment.WitnessFixtures
import Zkc.Core.Scheme.LinesCarry
import Zkc.Kernel.Normal

/-!
A scheme whose message is composed of more than one leaf, in the kernel.

The scheme whose response is a pair (`pairDecl`) holds the commitment, a point, and the pair
`(z, c = z)` of the type `(scalar, bool)`, which is not one leaf: its format is the scalar's
leaf followed by the Boolean's, the index `fin 2` (`pair_leaf_types`). Its layout is the
fixtures' with the leaf of `fin 2` (`pairLayoutModule`). Its record holds a leaf for every leaf
type of what the proof holds (`pair_holds_its_leaves`, `pair_leaf_for_each_type`). On the
prover's wire of the scheme's run at the witness `7`, the statement `13` and the nonce `5`
(the commitment `9`, the challenge `5`, the response `7` with the flag `false`) the transport
read as it comes writes the units `[9, 7, 0]` (`pair_wire_written`), and the format of the
pair reads its two units back, the second by the leaf at `fin 2`
(`pair_reads_back_the_units`).

The layout's law is not instantiated for this layout: the leaf of `fin 2`'s reader is not
found equal by the kernel to a term typed by hand, as the scalar's and the point's are
(`LineCarries.lean`), so the transport's `Carries` is not applied at this record. The same run
is evaluated natively end to end in `Zkc/Tests/CoreExec/LineLeaves.lean`: the verifier reads
the proof back and accepts it; with the controls of a missing leaf, a value that does not
cross and a reader that is not the writer's inverse.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 16000

theorem pair_resolves : (linesOf pairDecl).isSome = true := by decide +kernel

/-- The record of the scheme whose response is a pair. -/
@[irreducible] noncomputable def pairLines : Lines deployVocab :=
  (linesOf pairDecl).get pair_resolves


/-- **The pair is not one leaf**: its format reads the scalar's leaf and the index `fin 2`. -/
theorem pair_leaf_types : dPair.leafTypes = [dScalar, .fin 2] := rfl

/-- **What the proof holds, and the record's leaves**: the commitment and the pair; the leaves
of the point, of the scalar and of the index `fin 2`. -/
theorem pair_holds_its_leaves :
    pairLines.written.map (·.2) = [dPoint, dPair] ∧
      pairLines.leaves.map (·.1) = [dPoint, dScalar, .fin 2] :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- **The record has a leaf for every leaf type of every type that the proof holds.** -/
theorem pair_leaf_for_each_type :
    (pairLines.written.all fun held =>
      held.2.leafTypes.all fun leaf => (pairLines.leaves.find leaf).isSome) = true := by
  decide +kernel

/-- The pair of the run: the response `7` and the flag `false`. -/
def pairOfTheRun : deployModel.Val dPair := ((7 : Nat), (false, ()))

/-- The prover's wire of the scheme's run at the witness `7`, the statement `13` and the nonce
`5`: the commitment `9`, the challenge `5` told at the prover's occurrence, and the pair. -/
def pairSent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (5 : Nat),
    .message ⟨[], ⟨18⟩⟩ dPair pairOfTheRun]

/-- **The transport read as it comes writes `pairSent`**: the commitment, then the pair as the
response's byte and the flag's. -/
theorem pair_wire_written :
    ((pairLines.streaming deployModel).writes [] pairSent).toOption.bind
      (unitsOf deployModel pairLines) = some [9, 7, 0] := by
  decide +kernel

/-- The layout's unit is a byte. -/
theorem pair_unit : pairLines.unitTy = dByte := by kernel_rfl

/-- **The format of the pair reads its units back**: the response by the scalar's leaf and the
flag by the leaf at `fin 2`, and nothing is left. -/
theorem pair_reads_back_the_units :
    (pairLines.format deployModel dPair).read
        (cast (by rw [pair_unit]) ([7, 0] : List Nat)) =
      .ok (pairOfTheRun, []) := by
  kernel_rfl

end Zkc.Core.Tests.Deployment
