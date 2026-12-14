module

import Quod.Bytes.Natural
meta import Quod.Bytes.Natural

/-!
# Tests of the bytes of a natural

The one writer of a natural gives the stated digits, and the kernel computes them, also at
the largest natural that the tests of the canonical bytes write. The reader reads back what
the writer writes and refuses a longer form.
-/

namespace QuodTests.Bytes.Natural

open Quod.Datum.Bytes

/-! ## By the kernel -/

example : writeNatural 0 = [0] := by decide
example : writeNatural 127 = [127] := by decide
example : writeNatural 128 = [128, 1] := by decide
example : writeNatural 300 = [172, 2] := by decide
example : writeNatural 16384 = [128, 128, 1] := by decide
example : (writeNatural (2 ^ 200 + 1)).length = 29 := by decide
example : readNatural (writeNatural (2 ^ 200 + 1) ++ [7]) = some (2 ^ 200 + 1, [7]) := by decide

/-! ## By running -/

-- Every natural below 600, and naturals around powers of two up to 2 ^ 200, read back, with
-- the bytes after them left.
#guard (List.range 600).all fun n => readNatural (writeNatural n ++ [128]) == some (n, [128])
#guard (List.range 201).all fun k =>
  [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun n => readNatural (writeNatural n) == some (n, [])

-- A longer form of a natural is refused, and so are bytes that end inside a natural.
#guard [[128, 0], [129, 0], [128, 129, 0], [], [128], [255, 255]].all fun (bytes : List UInt8) =>
  readNatural bytes == none

end QuodTests.Bytes.Natural
