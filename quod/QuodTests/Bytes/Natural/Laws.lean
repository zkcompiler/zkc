module

import Quod.Bytes.Natural.Laws

/-!
# Tests of the laws of the bytes of a natural

Each law at an instance that meets its hypothesis: bytes that the reader accepts are the
writer's bytes of what it read, with the bytes that are left; and the reader accepts no second
form of a natural, so there is no instance of the law at one.
-/

namespace QuodTests.Bytes.Natural.Laws

open Quod.Datum.Bytes

-- Bytes that are read are the bytes of the natural that is read, and what is left.
example : [128, 1, 7] = writeNatural 128 ++ [7] :=
  readNatural_canonical [128, 1, 7] 128 [7] (by decide)

example : [172, 2] = writeNatural 300 ++ [] :=
  readNatural_canonical [172, 2] 300 [] (by decide)

-- A longer form of a natural is not read, so the law says nothing of it.
example : readNatural [128, 0] = none := by decide
example : readNatural [172, 128, 0] = none := by decide

-- What is written is read back, before any bytes.
example : readNatural (writeNatural 300 ++ [9, 9]) = some (300, [9, 9]) :=
  readNatural_writeNatural 300 [9, 9]

-- Two naturals with the same bytes are one.
example (first second : Nat) (same : writeNatural first = writeNatural second) : first = second :=
  writeNatural_injective first second same

end QuodTests.Bytes.Natural.Laws
