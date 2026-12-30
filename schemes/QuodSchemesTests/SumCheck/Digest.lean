module

import QuodSchemesTests.SumCheck.Programs
import Quod.Codec.Digest

/-!
# The digests of sum-check and of the tree of products

The kernel computes the digests of the generated verifier and of the generated prover of each of the
two schemes from their code (`Quod.Datum.Resolved.digestNumber`). The cases of the native side have
the four programs, and `scripts/check_native_cases.py` compares the digests that they have there
with these.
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

end QuodSchemesTests.SumCheck.Digest
