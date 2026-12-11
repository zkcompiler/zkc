module

import Quod.Bytes.Frame
meta import Quod.Bytes.Frame

/-!
# Tests of the bytes of a natural

The one writer of a natural gives the stated digits, and the kernel computes them, also at
the largest natural that the tests of the canonical bytes write. The reader of a list reads
back what the writer writes and refuses a longer form, and the frame's reader of an array
reads what it reads.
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

-- The frame writes a natural as these bytes after what it is given, by definition.
example (out : ByteArray) (value : Nat) :
    writeNat out value = (writeNatural value).foldl ByteArray.push out := rfl
example : (writeNat ⟨#[9]⟩ 300).data = #[9, 172, 2] := by decide

/-! ## By running -/

-- Every natural below 600, and naturals around powers of two up to 2 ^ 200, read back, with
-- the bytes after them left.
#guard (List.range 600).all fun n => readNatural (writeNatural n ++ [128]) == some (n, [128])
#guard (List.range 201).all fun k =>
  [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun n => readNatural (writeNatural n) == some (n, [])

-- A longer form of a natural is refused, and so are bytes that end inside a natural.
#guard [[128, 0], [129, 0], [128, 129, 0], [], [128], [255, 255]].all fun (bytes : List UInt8) =>
  readNatural bytes == none

/-- What the frame's reader gives at the front of bytes: the natural and the bytes after it. -/
meta def framed (bytes : List UInt8) : Option (Nat × List UInt8) :=
  match (readNat.run ⟨bytes.toArray⟩).run 0 with
  | .ok (value, position) => some (value, bytes.drop position)
  | .error _ => none

-- The frame's reader of an array reads what the reader of a list reads: of every sequence of
-- at most three bytes from a set that has the edges of a digit, and of what the writer writes.
#guard
  let edges : List UInt8 := [0, 1, 127, 128, 129, 255]
  let upTo3 := [[]] ++ edges.map ([·]) ++ (edges.flatMap fun a => edges.map ([a, ·])) ++
    (edges.flatMap fun a => edges.flatMap fun b => edges.map ([a, b, ·]))
  upTo3.all fun bytes => framed bytes == readNatural bytes
#guard (List.range 600).all fun n => framed (writeNatural n ++ [5]) == readNatural (writeNatural n ++ [5])

end QuodTests.Bytes.Natural
