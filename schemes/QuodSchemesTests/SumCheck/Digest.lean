module

import QuodSchemesTests.SumCheck.Programs
import Quod.Codec.Digest

/-!
# The digests of sum-check, of the tree of products and of a circuit

The kernel computes the digests of the generated verifier and of the generated prover of each of the
four schemes from their code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have
these programs, and `scripts/check_native_cases.py` compares the digests that they have there with
the ones here.
-/

namespace QuodSchemesTests.SumCheck.Digest

open Quod.Datum QuodSchemesTests.SumCheck.Programs

/-- The digest of the verifier of sum-check of a table. -/
theorem table_verifier_digest : Table.verifier.digestNumber =
    0x4380a8cef2e891d37d7ed8c7cc616ecd2f04cdcea0b4f009cc15b24b447f7c40 := by
  decide +kernel

/-- The digest of the prover of sum-check of a table. -/
theorem table_prover_digest : Table.prover.digestNumber =
    0xcf5cff7aa94fd06231ccf69b20b87f4a850d8a8ae6affa3eebaf0638e5ceef05 := by
  decide +kernel

/-- The digest of the verifier of the tree of products. -/
theorem tree_verifier_digest : Tree.verifier.digestNumber =
    0x6c878344e9a31393850042f4d29446d92a5d754cf09e606fe09d5246c0b46642 := by
  decide +kernel

/-- The digest of the prover of the tree of products. -/
theorem tree_prover_digest : Tree.prover.digestNumber =
    0x6905c6e1ba2089a9f213e67d376c4e8896efda7c16f1b3f88fd37ea8dd13abc3 := by
  decide +kernel

/-- The digest of the verifier of the outputs of a circuit. -/
theorem circuit_verifier_digest : Circuit.verifier.digestNumber =
    0x2024a038237d8f5d5e1d99c1369df1a22b44a4362f3a3b3928130b1608fc213e := by
  decide +kernel

/-- The digest of the prover of the outputs of a circuit. -/
theorem circuit_prover_digest : Circuit.prover.digestNumber =
    0x6beb263d6b710f3651f6cfe4b6660f412f103a1ac51fefcd3416894320caf6d9 := by
  decide +kernel

/-- The digest of the verifier of the value of outputs at a point. -/
theorem circuit_at_verifier_digest : CircuitAt.verifier.digestNumber =
    0x98a8c04305ae1004a112f2c6d8ab48283aa19cfcd79bedee9f722541c5291688 := by
  decide +kernel

/-- The digest of the prover of the value of outputs at a point. -/
theorem circuit_at_prover_digest : CircuitAt.prover.digestNumber =
    0xa8af1e2e7d986cc049cb540678adb6c900fe0c3c7dc31f448fbb8349aee1ffa9 := by
  decide +kernel

end QuodSchemesTests.SumCheck.Digest
