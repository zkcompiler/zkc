module

import QuodLibraryTests.Commitment.Datum
import QuodLibraryTests.Support.Statements

/-! The size of the tree's code: the statements of the check, the commit and the present are 14,
27 and 11 at the lengths 2, 8 and 2 ^ 20 and at a length over the kind's natural. The length is a
size in the code and no statement is repeated for it, so the number is the same at each. One of each
packs a digest that is said, and one of the check gives the bytes of a sibling. -/

namespace QuodLibraryTests.HashTree.Datum

open Quod.Datum QuodLibrary QuodLibraryTests.Commitment.Datum

example : ([Size.literal 2, .literal 8, .literal (2 ^ 20), Size.two ((Size.parameter 0).add
    (.literal 1))].map fun length => (HashTree.layout? length).map fun layout =>
      let code := HashTree.code key% "v" 0 32 [] (vectorKind key% "v" 1 length) layout
      [code.check, code.commit, code.present].map (bodyCount ·.source.body)) =
    List.replicate 4 (some [14, 27, 11]) := by decide +kernel

end QuodLibraryTests.HashTree.Datum
