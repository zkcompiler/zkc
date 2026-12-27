module

public import Demonstrandum.Statement.Published.Verdict
public import QuodSchemes.OpenedEntry.Published
import Demonstrandum.Publication.Verdict
import QuodSchemes.OpenedEntry.Soundness

/-!
# The verdicts of the published opened entry

**The kernel decides that the verifier of the published digest accepts a proof** (`accepted`), on
the bytes that somebody holds. The proof opens a position of a vector that a tree commits, so the
verdict asks the hash of the line and the hash of the tree. It is rejected beside the false claim,
and with one bit turned in the root, in the answer or in a sibling (`rejected`).

**Every claim and every proof has a verdict** (`exists_verdict`): the law of the verdict, at what a
published statement asks of the instance (`runsAt`).
-/

namespace QuodSchemesTests.OpenedEntry.Verdict

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Published
open QuodLibrary (catalogue)

public section

/-! ## Decided verdicts -/

/-- The bytes of a proof of the true claim: what the generated prover gives of the vector of four
zeros in the cases of the native side (`erat/cases/instances.txt`). It is two messages, each after
the count of its bytes: the root of 32 bytes, and the opening, which is the answer zero in one byte
and the two siblings of 32 bytes. -/
def proof : List UInt8 :=
  [0x20, 0x20, 0xf3, 0x3d, 0x54, 0xc4, 0x9f, 0xf7, 0x2a, 0x7f, 0x27, 0x17, 0x4e, 0xa2, 0x94, 0x31,
    0x61, 0x75, 0xd9, 0x60, 0x57, 0x39, 0xe4, 0x31, 0xef, 0x57, 0xe2, 0x90, 0x49, 0x4d, 0x5f, 0xd1,
    0x8a, 0x41, 0x00, 0x34, 0xf7, 0x1e, 0x2c, 0xb8, 0x4a, 0x57, 0xc2, 0x9c, 0xe3, 0x61, 0x0f, 0x62,
    0x8a, 0x9d, 0x60, 0x9a, 0xab, 0x20, 0x3c, 0xf7, 0xc9, 0x2d, 0xed, 0x1c, 0xa6, 0x1e, 0x35, 0xd3,
    0x65, 0x53, 0xd4, 0xd5, 0x51, 0x61, 0x51, 0xe4, 0x0e, 0x79, 0x60, 0x71, 0x62, 0x01, 0x43, 0x35,
    0x06, 0x53, 0xe2, 0x4c, 0x28, 0x71, 0x9d, 0xfd, 0x17, 0x7a, 0x48, 0x46, 0x63, 0x3b, 0x09, 0xc2,
    0x88, 0x24, 0xca]

/-- **The verifier of the published digest accepts the true claim and the proof.** -/
theorem accepted : ∃ whole : Quod.Datum.Instance,
    whole.digest = 0xcc236de053537bc15963f28beb063c2450858656fc7a863b2cd30410aadc3694 ∧
      whole.verdict catalogue [1] proof = some true :=
  ⟨deployed, digest_opening, by decide +kernel⟩

/-- The places of the proof that are tried: in the root, the answer, the first sibling and the
second. -/
def turned : List Nat := [1, 34, 36, 98]

/-- **It rejects the proof beside the false claim, and each proof with one bit turned.** -/
theorem rejected : deployed.verdict catalogue [0] proof = some false ∧
    turned.map (fun place =>
      deployed.verdict catalogue [1] (proof.modify place (· ^^^ 1))) =
        List.replicate 4 (some false) := by
  decide +kernel

/-! ## Every claim and every proof -/

/-- What a statement asks of an instance holds of the published one, at what its deployment
means. -/
theorem runsAt : deployed.RunsAt catalogue .bool deployedAssembly := by
  obtain ⟨b, -, runs⟩ := publishes.runsAt Soundness.sound_holds
  cases runs.meant.symm.trans meant
  exact runs

/-- **Every claim and every proof has a verdict.** -/
theorem exists_verdict (claim : Bool) (proof : List UInt8) :
    (deployed.verdict catalogue (if claim then [1] else [0]) proof).isSome :=
  (runsAt.verdict_isSome_iff _ proof).mpr
    ((Quod.Datum.Instance.isClaim_iff runsAt.meant rfl).mpr ⟨claim, by cases claim <;> rfl⟩)

-- Bytes that are no claim have none.
example : deployed.verdict catalogue [2] proof = none ∧
    deployed.verdict catalogue [] proof = none := by decide +kernel

end

end QuodSchemesTests.OpenedEntry.Verdict
