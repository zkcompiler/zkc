module

public import Demonstrandum.Statement.Published.Verdict
public import QuodSchemes.OpenedEntry.Published
import Demonstrandum.Publication.Verdict
import QuodSchemes.Record.Instance

/-!
# The verdicts of the published opened entry

**The kernel decides that the verifier of the published digest accepts a proof** (`accepted`), on
the bytes that somebody holds. The proof opens a position of a vector that a tree commits, so the
verdict asks the hash of the line and the hash of the tree. It is rejected beside the false claim,
and with one bit turned in the root, in the answer or in a sibling (`rejected`).

**Every claim and every proof has a verdict** (`exists_verdict`): the law of the verdict, at what a
published statement asks of the instance. That is had from the record of the text and from no goal
(`runsAt`).
-/

namespace QuodSchemesTests.OpenedEntry.Verdict

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Published
open QuodLibrary (catalogue)

public section

/-! ## Decided verdicts -/

/-- The bytes of a proof of the true claim: what the generated prover gives of the vector of four
zeros, in the example `zero-everywhere` of the release (`releases/opened-entry/examples.txt`). It is
two messages, each after the count of its bytes: the root of 32 bytes, and the opening, which is the
answer zero in one byte and the two siblings of 32 bytes. -/
@[expose] def proof : List UInt8 :=
  [0x20, 0x87, 0xe7, 0x54, 0x4b, 0x96, 0xaf, 0x4e, 0xbb, 0x43, 0x37, 0x52, 0xc6, 0x83, 0x5b, 0x12,
    0x7d, 0xc4, 0xa4, 0xce, 0xab, 0x6a, 0x08, 0x9e, 0x50, 0xee, 0x66, 0x22, 0x88, 0x11, 0xa4, 0x25,
    0x8e, 0x41, 0x00, 0x8d, 0x43, 0x84, 0xb2, 0xeb, 0xef, 0x6c, 0x82, 0xeb, 0x40, 0x79, 0x2f, 0xd2,
    0xeb, 0x22, 0x2b, 0x63, 0x56, 0xa1, 0xfe, 0xdb, 0x13, 0x14, 0x03, 0xde, 0x3d, 0x5b, 0x20, 0x12,
    0xbd, 0xa6, 0x9a, 0xa9, 0xc8, 0xc1, 0x82, 0x9d, 0xb1, 0x65, 0xd8, 0xf3, 0xf8, 0x1a, 0x83, 0xb4,
    0xbc, 0xb3, 0xef, 0xad, 0x9c, 0xb7, 0xa4, 0x50, 0x6f, 0x70, 0x6d, 0x77, 0x90, 0xd5, 0x15, 0xf4,
    0x77, 0x08, 0xbb]

/-- **The verifier of the published digest accepts the true claim and the proof.** -/
theorem accepted : ∃ whole : Quod.Datum.Instance,
    whole.digest = 0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e ∧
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
theorem runsAt : deployed.RunsAt catalogue .bool assembly :=
  Scheme.runsAt_of_made rfl made meant rfl ⟨rfl, rfl, rfl, rfl⟩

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
