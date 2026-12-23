module

import QuodLibraryTests.Commitment.Datum
import QuodLibraryTests.Support.Statements

/-! The size of the tree's code: the statements of the check, the commit and the present are 12,
26 and 10 at the lengths 2, 8 and 2 ^ 20 and at a length over the kind's natural. The length is a
size in the code and no statement is repeated for it, so the number is the same at each. The
prover's programs of `QuodLibrary.Tree` keep 19, 33 and 152 statements at the three lengths and
open in 25, 47 and 234 (`QuodLibraryTests.Tree.Programs`). -/

namespace QuodLibraryTests.HashTree.Datum

open Quod.Datum QuodLibrary QuodLibraryTests.Commitment.Datum

example : ([Size.literal 2, .literal 8, .literal (2 ^ 20), Size.two ((Size.parameter 0).add
    (.literal 1))].map fun length => (HashTree.layout? length).map fun layout =>
      let code := HashTree.code key% "v" 0 32 [] (vectorKind key% "v" 1 length) layout
      [code.check, code.commit, code.present].map (bodyCount ·.source.body)) =
    List.replicate 4 (some [12, 26, 10]) := by decide +kernel

end QuodLibraryTests.HashTree.Datum
