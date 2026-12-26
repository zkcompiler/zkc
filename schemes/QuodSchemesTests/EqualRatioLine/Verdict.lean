module

public import Demonstrandum.Statement.Published.Verdict
public import QuodSchemes.EqualRatioLine.Published
import Demonstrandum.Publication.Verdict
import Demonstrandum.Semantics.Format
import QuodSchemes.EqualRatioLine.Soundness

/-!
# The verdicts of the published equal ratio over the line

The instance is the one that `QuodSchemes.EqualRatioLine.Published` publishes, over the integers
modulo `2 ^ 255 - 19`.

**The kernel decides that the verifier of its digest accepts a proof** (`accepted`), on the bytes
that somebody holds, and that it rejects the same proof of another claim (`rejected`).

**Every claim and every proof has a verdict** (`exists_verdict`): the law of the verdict, at what a
published statement asks of the instance (`runsAt`).
-/

namespace QuodSchemesTests.EqualRatioLine.Verdict

open Quod.Datum Demonstrandum QuodSchemes.EqualRatioLine QuodSchemes.EqualRatioLine.Published
open QuodLibrary.Arithmetic (naturalBytes)
open QuodLibrary.Arithmetic.Primes (p25519)

public section

/-- The instance that is published. -/
abbrev published : Quod.Datum.Instance := deployed 64 p25519 32

/-! ## Decided verdicts -/

/-- The bytes of the claim `(3, 5, 3 * x, last)`, where `x` is `2 ^ 200 + 7`. Its witness is `x`
where the last element is `5 * x`, and it has none otherwise. -/
def claiming (last : Nat) : List UInt8 :=
  [3, 5, 3 * (2 ^ 200 + 7), last].flatMap (naturalBytes 32)

/-- The bytes of a proof of the claim that has a witness: the one that the generated prover gives in
the cases of the native side (`erat/cases/instances.txt`). -/
def proof : List UInt8 :=
  [0x40, 0xbb, 0xd1, 0xbb, 0x29, 0xb9, 0xdf, 0xf9, 0xfa, 0x9f, 0x4c, 0xad, 0x6a, 0xfa, 0x5a, 0xce,
    0x14, 0x15, 0x50, 0xea, 0x56, 0x92, 0x84, 0x17, 0x27, 0x83, 0x81, 0x8e, 0xb6, 0xba, 0x6d, 0x9d,
    0x3b, 0x8d, 0x5d, 0x8e, 0x45, 0xdf, 0x74, 0xa0, 0xf7, 0x5f, 0x2a, 0x76, 0x5c, 0xa1, 0x97, 0x02,
    0x78, 0x78, 0x85, 0x86, 0x3b, 0x49, 0x32, 0x27, 0x41, 0x85, 0x82, 0xed, 0xda, 0xe1, 0xb6, 0x5b,
    0x63, 0x20, 0xb7, 0x19, 0xec, 0xd1, 0xf1, 0x48, 0xab, 0xef, 0x7c, 0xc5, 0x5b, 0x88, 0xbc, 0x4e,
    0xa1, 0xe0, 0x5e, 0x9a, 0x3d, 0x6b, 0x96, 0x8b, 0x87, 0xce, 0x4e, 0xaf, 0x8f, 0x97, 0x37, 0xec,
    0x16, 0x78]

/-- **The verifier of the published digest accepts the claim and the proof.** -/
theorem accepted : ∃ whole : Quod.Datum.Instance,
    whole.digest = 0xf4f6cf96f1ac51a22b3e0002c637d78f40540c5315234b7ba76a349613aafa56 ∧
      whole.verdict QuodLibrary.catalogue (claiming (5 * (2 ^ 200 + 7))) proof = some true :=
  ⟨published, digest_p25519, by decide +kernel⟩

/-- It rejects the proof beside a claim that has no witness. -/
theorem rejected :
    published.verdict QuodLibrary.catalogue (claiming (5 * (2 ^ 200 + 7) + 1)) proof =
      some false := by
  decide +kernel

/-! ## Every claim and every proof -/

/-- What a statement asks of an instance holds of the published one, at what its deployment
means. -/
theorem runsAt :
    published.RunsAt QuodLibrary.catalogue claim (deployedAssembly takes_p25519 decided_wide) := by
  let _ := uniform p25519
  obtain ⟨b, -, runs⟩ :=
    (publishes decided_wide takes_p25519 (by decide) (by decide)).runsAt
      (sound_holds (ZMod p25519) (presented p25519 32 takes_p25519) decided_wide
        (by decide +kernel))
  cases runs.meant.symm.trans (meant takes_p25519 decided_wide (by decide))
  exact runs

/-- **Every claim and every proof has a verdict.** -/
theorem exists_verdict (stated : El (QuodLibrary.Arithmetic.carrier (ZMod p25519)) claim)
    (proof : List UInt8) :
    (published.verdict QuodLibrary.catalogue
      (writeValue (deployedAssembly takes_p25519 decided_wide).model.interpretation.formats 0 claim
        stated) proof).isSome := by
  refine (runsAt.verdict_isSome_iff _ proof).mpr ⟨stated, ?_⟩
  have back := readValue_writeValue
    (deployedAssembly takes_p25519 decided_wide).model.interpretation.formats 0
    (SuppliedType.formats_readsBack _ 0) claim rfl stated []
  rwa [List.append_nil] at back

end

end QuodSchemesTests.EqualRatioLine.Verdict
